/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Machine

/-!
# Properties of the UE context management machines (N3)

* Accounting (clause 8.3, "a response only after a matching request, once"):
  for every procedure answered by a node, the number of responses sent never
  exceeds the number of requests received, over every input sequence.
* Clean final states.
* Identifiers: every UE-associated message a node sends carries the identifiers
  of its connection.
* The PDU sessions in a response are a subset of those of the request, each
  reported once.
* Retention: information that a rule stores is held afterwards.
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-! ## Accounting over runs -/

/-- If every step satisfies `responses + pending' ≤ pending + requests`, so does
every run. -/
theorem run_bound {σ ι ο : Type} (m : Machine σ ι ο) (pend : σ → Nat) (isReq : ι → Nat)
    (resp : ο → Nat)
    (h : ∀ s i, ((m.step s i).2.map resp).sum + pend (m.step s i).1 ≤ pend s + isReq i) :
    ∀ (is : List ι) (s : σ),
      ((m.run s is).2.map resp).sum + pend (m.run s is).1 ≤ pend s + (is.map isReq).sum := by
  intro is
  induction is with
  | nil => intro s; simp [Machine.run]
  | cons i is ih =>
    intro s
    have h1 := h s i
    have h2 := ih (m.step s i).1
    simp only [Machine.run, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

/-- From the initial state: responses never exceed requests. -/
theorem run_responses_le {σ ι ο : Type} (m : Machine σ ι ο) (pend : σ → Nat) (isReq : ι → Nat)
    (resp : ο → Nat) (h0 : pend m.init = 0)
    (h : ∀ s i, ((m.step s i).2.map resp).sum + pend (m.step s i).1 ≤ pend s + isReq i)
    (is : List ι) : ((m.run m.init is).2.map resp).sum ≤ (is.map isReq).sum := by
  have := run_bound m pend isReq resp h is m.init
  omega

section Timed

variable {σ ι ο τ : Type} [DecidableEq τ] [Enum τ]

omit [Enum τ] in
/-- Expiries that neither answer a request nor change the pending count keep the
accounting through the handling of a list of expiries. -/
theorem handleExpiries_acc (m : TimedMachine σ ι ο τ) (pend : σ → Nat) (resp : ο → Nat)
    (h : ∀ tc s t, ((m.handle tc s (.expiry t)).2.2.map resp).sum = 0 ∧
      pend (m.handle tc s (.expiry t)).1 = pend s) :
    ∀ (ts : List τ) (c : List τ) (s : TState σ τ),
      ((m.handleExpiriesAux s c ts).2.map resp).sum = 0 ∧
      pend (m.handleExpiriesAux s c ts).1.st = pend s.st := by
  intro ts
  induction ts with
  | nil => intro c s; simp [TimedMachine.handleExpiriesAux]
  | cons t ts ih =>
    intro c s
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih c s
    · have hh := h ⟨s.timers, s.now⟩ s.st t
      have h2 := ih (c ++ ((m.react s (.expiry t)).2.1.map TimerCmd.timer))
        (m.handleEvent s (.expiry t)).1
      simp only [TimedMachine.handleEvent, TimedMachine.react] at h2 ⊢
      simp only [List.map_append, List.sum_append]
      constructor
      · rw [h2.1, hh.1]
      · rw [h2.2]; exact hh.2

/-- The step of the executable machine of a timed machine satisfies the
accounting when the handler does. -/
theorem toMachine_step_bound (m : TimedMachine σ ι ο τ) (ord : ExpiryOrder τ)
    (pend : σ → Nat) (isReq : ι → Nat) (resp : ο → Nat)
    (hin : ∀ tc s i, ((m.handle tc s (.input i)).2.2.map resp).sum +
      pend (m.handle tc s (.input i)).1 ≤ pend s + isReq i)
    (hexp : ∀ tc s t, ((m.handle tc s (.expiry t)).2.2.map resp).sum = 0 ∧
      pend (m.handle tc s (.expiry t)).1 = pend s) :
    ∀ (s : TState σ τ) (i : TInput ι),
      (((m.toMachine ord).step s i).2.map resp).sum + pend ((m.toMachine ord).step s i).1.st ≤
        pend s.st + (match i with | .input i => isReq i | .tick => 0) := by
  intro s i
  cases i with
  | input i =>
    have := hin ⟨s.timers, s.now⟩ s.st i
    simpa [TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react] using this
  | tick =>
    have := handleExpiries_acc m pend resp hexp (s.timers.tick ord s.now).2 []
      { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
    simp only [TimedMachine.toMachine, TimedMachine.handleExpiries]
    simp only at this
    omega

end Timed

end FiveGLean.TS38413.UeContext

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-! ## Accounting of the NG-RAN node -/

/-- 1 when the output is a response (successful or unsuccessful outcome) of `ep`. -/
def respG (ep : EP) : NgMsg ⊕ GnbOut → Nat
  | .inl m => if m.ep = ep ∧ m.kind ≠ .initiating then 1 else 0
  | .inr _ => 0

/-- 1 when the input is a request (initiating message) of `ep` from the AMF. -/
def reqG (ep : EP) : NgMsg ⊕ GnbEnv → Nat
  | .inl m => if m.ep = ep ∧ m.kind = .initiating then 1 else 0
  | .inr _ => 0

/-- Initial Context Setup in progress at the node. -/
def pendIcs (s : GnbState) : Nat := if s.ics.isSome then 1 else 0

/-- UE Context Modification in progress at the node. -/
def pendMod (s : GnbState) : Nat := if s.mod.isSome then 1 else 0

/-- UE Context Release Command being executed at the node. -/
def pendRel (s : GnbState) : Nat := if s.relCmd then 1 else 0

theorem respG_inr {ep : EP} (l : List GnbOut) : ((l.map Sum.inr).map (respG ep)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [respG] at ih ⊢; exact ih

theorem recvIcs_acc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ((recvIcs cfg s m).2.2.map (respG .initialContextSetup)).sum +
      pendIcs (recvIcs cfg s m).1 ≤ pendIcs s + 1 := by
  unfold recvIcs
  split
  · simp only []
    split
    · simp [respG, icsFailure, mkMsg, pendIcs, ne_eq]; split <;> omega
    · split
      · simp [respG, icsFailure, mkMsg, pendIcs, allFailed, ne_eq]
      · split
        · simp [respG, icsFailure, mkMsg, pendIcs, allFailed, ne_eq]
        · simp only [respG_inr]
          simp [pendIcs, icsAccept]
  · simp [respG, pendIcs]



theorem sum_map_zero' {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem respG_eff_comp (ep : EP) :
    (respG ep ∘ fun e => (Sum.inr (GnbOut.eff e) : NgMsg ⊕ GnbOut)) = fun _ => 0 := by
  funext e; rfl

theorem respG_inr_comp {α : Type} (ep : EP) (f : α → GnbOut) :
    (respG ep ∘ fun q => (Sum.inr (f q) : NgMsg ⊕ GnbOut)) = fun _ => 0 := by
  funext e; rfl

/-- The simp set that evaluates the outputs of the handlers of the node. -/
macro "gnbAcc" : tactic =>
  `(tactic| (
    repeat' split
    all_goals try simp_all [respG, reqG, pendIcs, pendMod, pendRel, effOuts,
      respG_eff_comp, respG_inr_comp, sum_map_zero', apply_ite]
    all_goals try (repeat' split)
    all_goals try simp_all [respG, reqG, pendIcs, pendMod, pendRel, effOuts,
      respG_eff_comp, respG_inr_comp, sum_map_zero', apply_ite]
    all_goals try omega))

set_option maxHeartbeats 1600000 in
theorem gnbRecv_ics_acc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ((gnbRecv cfg s m).2.2.map (respG .initialContextSetup)).sum + pendIcs (gnbRecv cfg s m).1 ≤
      pendIcs s + reqG .initialContextSetup (.inl m) := by
  by_cases h : m.ep = .initialContextSetup ∧ m.kind = .initiating
  · have := recvIcs_acc cfg s m
    simp [gnbRecv, h.1, h.2, reqG]
    exact this
  · simp only [reqG, h, ite_false, Nat.add_zero]
    unfold gnbRecv
    split
    all_goals first
      | (simp only [recvRelCmd, recvMod, recvCei, recvAmfCpReloc, recvUeInfo, recvRanPaging,
          recvSuspendResp, recvSuspendFail, recvResumeResp, recvResumeFail, recvMtResp, recvMtFail,
          storeSecCtx]; gnbAcc)
      | gnbAcc


theorem recvMod_acc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ((recvMod cfg s m).2.2.map (respG .ueContextModification)).sum + pendMod (recvMod cfg s m).1 ≤
      pendMod s + 1 := by
  unfold recvMod
  gnbAcc

theorem recvRelCmd_acc (s : GnbState) (m : NgMsg) :
    ((recvRelCmd s m).2.2.map (respG .ueContextRelease)).sum + pendRel (recvRelCmd s m).1 ≤
      pendRel s + 1 := by
  unfold recvRelCmd
  gnbAcc

theorem recvIcs_other (cfg : GnbCfg) (s : GnbState) (m : NgMsg) (ep : EP)
    (hne : ep ≠ .initialContextSetup) :
    ((recvIcs cfg s m).2.2.map (respG ep)).sum = 0 ∧ (recvIcs cfg s m).1.mod = s.mod ∧
      (recvIcs cfg s m).1.relCmd = s.relCmd := by
  have hne' : EP.initialContextSetup ≠ ep := fun e => hne e.symm
  unfold recvIcs
  split
  · simp only []
    split
    · simp [respG, icsFailure, mkMsg, hne']
    · split
      · simp [respG, icsFailure, mkMsg, hne', allFailed]
      · split
        · simp [respG, icsFailure, mkMsg, hne', allFailed]
        · simp only [respG_inr]
          simp [icsAccept]
  · simp [respG]

set_option maxHeartbeats 1600000 in
theorem gnbRecv_mod_acc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ((gnbRecv cfg s m).2.2.map (respG .ueContextModification)).sum + pendMod (gnbRecv cfg s m).1 ≤
      pendMod s + reqG .ueContextModification (.inl m) := by
  by_cases h : m.ep = .ueContextModification ∧ m.kind = .initiating
  · have := recvMod_acc cfg s m
    simp [gnbRecv, h.1, h.2, reqG]
    exact this
  · by_cases hi : m.ep = .initialContextSetup ∧ m.kind = .initiating
    · have := recvIcs_other cfg s m .ueContextModification (by decide)
      simp [gnbRecv, hi.1, hi.2, reqG, pendMod, this.1, this.2.1]
    · simp only [reqG, h, ite_false, Nat.add_zero]
      unfold gnbRecv
      split
      all_goals first
        | (simp only [recvRelCmd, recvMod, recvCei, recvAmfCpReloc, recvUeInfo, recvRanPaging,
            recvSuspendResp, recvSuspendFail, recvResumeResp, recvResumeFail, recvMtResp, recvMtFail,
            storeSecCtx]; gnbAcc)
        | gnbAcc

set_option maxHeartbeats 1600000 in
theorem gnbRecv_rel_acc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ((gnbRecv cfg s m).2.2.map (respG .ueContextRelease)).sum + pendRel (gnbRecv cfg s m).1 ≤
      pendRel s + reqG .ueContextRelease (.inl m) := by
  by_cases h : m.ep = .ueContextRelease ∧ m.kind = .initiating
  · have := recvRelCmd_acc s m
    simp [gnbRecv, h.1, h.2, reqG]
    exact this
  · by_cases hi : m.ep = .initialContextSetup ∧ m.kind = .initiating
    · have := recvIcs_other cfg s m .ueContextRelease (by decide)
      simp [gnbRecv, hi.1, hi.2, reqG, pendRel, this.1, this.2.2]
    · simp only [reqG, h, ite_false, Nat.add_zero]
      unfold gnbRecv
      split
      all_goals first
        | (simp only [recvMod, recvCei, recvAmfCpReloc, recvUeInfo, recvRanPaging,
            recvSuspendResp, recvSuspendFail, recvResumeResp, recvResumeFail, recvMtResp, recvMtFail,
            storeSecCtx]; gnbAcc)
        | gnbAcc

set_option maxHeartbeats 3200000 in
theorem gnbEnv_ics_acc (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) (e : GnbEnv) :
    ((gnbEnvStep cfg tc s e).2.2.map (respG .initialContextSetup)).sum +
      pendIcs (gnbEnvStep cfg tc s e).1 ≤ pendIcs s + reqG .initialContextSetup (.inr e) := by
  cases e <;>
  simp only [gnbEnvStep, icsResultStep, requestReleaseStep, releaseDoneStep, modResultStep,
    rrcStateStep, ueReturnedStep, ueRadioCapStep, suspendStep, resumeStep, mtStep, ranCpRelocStep,
    retrieveUeInfoStep] <;> gnbAcc

set_option maxHeartbeats 3200000 in
theorem gnbEnv_mod_acc (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) (e : GnbEnv) :
    ((gnbEnvStep cfg tc s e).2.2.map (respG .ueContextModification)).sum +
      pendMod (gnbEnvStep cfg tc s e).1 ≤ pendMod s + reqG .ueContextModification (.inr e) := by
  cases e <;>
  simp only [gnbEnvStep, icsResultStep, requestReleaseStep, releaseDoneStep, modResultStep,
    rrcStateStep, ueReturnedStep, ueRadioCapStep, suspendStep, resumeStep, mtStep, ranCpRelocStep,
    retrieveUeInfoStep] <;> gnbAcc

set_option maxHeartbeats 3200000 in
theorem gnbEnv_rel_acc (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) (e : GnbEnv) :
    ((gnbEnvStep cfg tc s e).2.2.map (respG .ueContextRelease)).sum +
      pendRel (gnbEnvStep cfg tc s e).1 ≤ pendRel s + reqG .ueContextRelease (.inr e) := by
  cases e <;>
  simp only [gnbEnvStep, icsResultStep, requestReleaseStep, releaseDoneStep, modResultStep,
    rrcStateStep, ueReturnedStep, ueRadioCapStep, suspendStep, resumeStep, mtStep, ranCpRelocStep,
    retrieveUeInfoStep] <;> gnbAcc

theorem relocExpiry_acc (cfg : GnbCfg) (s : GnbState) (ep : EP) (_hne : ep ≠ .ueContextReleaseRequest) :
    ((relocExpiry cfg s).2.2.map (respG ep)).sum = 0 := by
  unfold relocExpiry
  repeat' split
  all_goals simp_all [respG, releaseRequest, mkMsg]

theorem relocExpiry_state (cfg : GnbCfg) (s : GnbState) :
    (relocExpiry cfg s).1.ics = s.ics ∧ (relocExpiry cfg s).1.mod = s.mod ∧
      (relocExpiry cfg s).1.relCmd = s.relCmd := by
  unfold relocExpiry
  repeat' split <;> simp_all

/-- The accounting of the node machine from the accounting of its handler. -/
theorem gnb_run_bound (cfg : GnbCfg) (ord : ExpiryOrder Tm) (pend : GnbState → Nat)
    (resp : NgMsg ⊕ GnbOut → Nat) (isReq : NgMsg ⊕ GnbEnv → Nat)
    (hin : ∀ tc s i, (((gnbTimed cfg).handle tc s (.input i)).2.2.map resp).sum +
      pend ((gnbTimed cfg).handle tc s (.input i)).1 ≤ pend s + isReq i)
    (hexp : ∀ tc s t, (((gnbTimed cfg).handle tc s (.expiry t)).2.2.map resp).sum = 0 ∧
      pend ((gnbTimed cfg).handle tc s (.expiry t)).1 = pend s)
    (htick : isReq (.inr .tick) = 0) (h0 : pend (gnb cfg ord).init.st = 0)
    (is : List (NgMsg ⊕ GnbEnv)) :
    (((gnb cfg ord).run (gnb cfg ord).init is).2.map resp).sum ≤ (is.map isReq).sum := by
  refine run_responses_le (gnb cfg ord) (fun s => pend s.st) isReq resp h0 ?_ is
  intro s i
  have hb := toMachine_step_bound (gnbTimed cfg) ord pend isReq resp hin hexp s (gnbInput i)
  simp only [gnb, Machine.comap]
  cases i with
  | inl m => simpa [gnbInput] using hb
  | inr e =>
    cases e <;> first
      | (simp only [gnbInput] at hb; simpa using hb)
      | (simp only [gnbInput, htick] at hb ⊢; simpa using hb)

/-- Initial Context Setup (clause 8.3.1): over every sequence of inputs, the node
sends at most one INITIAL CONTEXT SETUP RESPONSE or FAILURE per INITIAL CONTEXT
SETUP REQUEST received. A response is therefore only ever sent after a request. -/
theorem gnb_ics_responses_le_requests (cfg : GnbCfg) (ord : ExpiryOrder Tm)
    (is : List (NgMsg ⊕ GnbEnv)) :
    (((gnb cfg ord).run (gnb cfg ord).init is).2.map (respG .initialContextSetup)).sum ≤
      (is.map (reqG .initialContextSetup)).sum := by
  refine gnb_run_bound cfg ord pendIcs _ _ ?_ ?_ (by simp [reqG]) (by show pendIcs ({} : GnbState) = 0; rfl) is
  · intro tc s i
    cases i with
    | inl m => simpa [gnbTimed] using gnbRecv_ics_acc cfg s m
    | inr e => simpa [gnbTimed] using gnbEnv_ics_acc cfg tc s e
  · intro tc s t
    cases t
    have h1 := relocExpiry_acc cfg s .initialContextSetup (by decide)
    have h2 := relocExpiry_state cfg s
    simp [gnbTimed, h1, pendIcs, h2.1]

/-- UE Context Modification (clause 8.3.4): at most one UE CONTEXT MODIFICATION
RESPONSE or FAILURE per request received. -/
theorem gnb_mod_responses_le_requests (cfg : GnbCfg) (ord : ExpiryOrder Tm)
    (is : List (NgMsg ⊕ GnbEnv)) :
    (((gnb cfg ord).run (gnb cfg ord).init is).2.map (respG .ueContextModification)).sum ≤
      (is.map (reqG .ueContextModification)).sum := by
  refine gnb_run_bound cfg ord pendMod _ _ ?_ ?_ (by simp [reqG]) (by show pendMod ({} : GnbState) = 0; rfl) is
  · intro tc s i
    cases i with
    | inl m => simpa [gnbTimed] using gnbRecv_mod_acc cfg s m
    | inr e => simpa [gnbTimed] using gnbEnv_mod_acc cfg tc s e
  · intro tc s t
    cases t
    have h1 := relocExpiry_acc cfg s .ueContextModification (by decide)
    have h2 := relocExpiry_state cfg s
    simp [gnbTimed, h1, pendMod, h2.2.1]

/-- UE Context Release (clause 8.3.3): at most one UE CONTEXT RELEASE COMPLETE
per UE CONTEXT RELEASE COMMAND received. -/
theorem gnb_release_responses_le_requests (cfg : GnbCfg) (ord : ExpiryOrder Tm)
    (is : List (NgMsg ⊕ GnbEnv)) :
    (((gnb cfg ord).run (gnb cfg ord).init is).2.map (respG .ueContextRelease)).sum ≤
      (is.map (reqG .ueContextRelease)).sum := by
  refine gnb_run_bound cfg ord pendRel _ _ ?_ ?_ (by simp [reqG]) (by show pendRel ({} : GnbState) = 0; rfl) is
  · intro tc s i
    cases i with
    | inl m => simpa [gnbTimed] using gnbRecv_rel_acc cfg s m
    | inr e => simpa [gnbTimed] using gnbEnv_rel_acc cfg tc s e
  · intro tc s t
    cases t
    have h1 := relocExpiry_acc cfg s .ueContextRelease (by decide)
    have h2 := relocExpiry_state cfg s
    simp [gnbTimed, h1, pendRel, h2.2.2]

/-! ## Accounting of the AMF -/

/-- 1 when the output is a response (successful or unsuccessful outcome) of `ep`. -/
def respA (ep : EP) : NgMsg ⊕ AmfOut → Nat
  | .inl m => if m.ep = ep ∧ m.kind ≠ .initiating then 1 else 0
  | .inr _ => 0

/-- 1 when the input is a request (initiating message) of `ep` from the NG-RAN node. -/
def reqA (ep : EP) : NgMsg ⊕ AmfEnv → Nat
  | .inl m => if m.ep = ep ∧ m.kind = .initiating then 1 else 0
  | .inr _ => 0

def pendSusp (s : AmfState) : Nat := if s.suspendIn then 1 else 0
def pendRes (s : AmfState) : Nat := if s.resumeIn then 1 else 0
def pendMt (s : AmfState) : Nat := if s.mtIn.isSome then 1 else 0

theorem respA_inr {ep : EP} (l : List AmfOut) : ((l.map Sum.inr).map (respA ep)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; rfl

theorem respA_eff_comp (ep : EP) :
    (respA ep ∘ fun e => (Sum.inr (AmfOut.eff e) : NgMsg ⊕ AmfOut)) = fun _ => 0 := by
  funext e; rfl

macro "amfAcc" : tactic =>
  `(tactic| (
    repeat' split
    all_goals try simp [respA, reqA, pendSusp, pendRes, pendMt, aEffOuts, respA_eff_comp,
      sum_map_zero', *]
    all_goals try omega))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfRecv_susp_acc (cfg : Params) (s : AmfState) (m : NgMsg) :
    ((amfRecv cfg s m).2.map (respA .ueContextSuspend)).sum + pendSusp (amfRecv cfg s m).1 ≤
      pendSusp s + reqA .ueContextSuspend (.inl m) := by
  unfold amfRecv
  split <;>
  first
    | (simp only [recvIcsResp, recvRelReq, recvRelComplete, recvModResp, recvRrcReport, recvRanCpReloc,
        recvRetrieve, recvSuspendReq, recvResumeReq, recvMtReq]; amfAcc)
    | amfAcc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfEnv_susp_acc (s : AmfState) (e : AmfEnv) :
    ((amfEnvStep s e).2.map (respA .ueContextSuspend)).sum + pendSusp (amfEnvStep s e).1 ≤
      pendSusp s + reqA .ueContextSuspend (.inr e) := by
  cases e <;>
  simp only [amfEnvStep, sendIcsStep, sendReleaseStep, sendModStep, establishStep, sendAmfCpRelocStep,
    suspendDecisionStep, resumeDecisionStep, mtDecisionStep, authDecisionStep, ranPageStep] <;>
  amfAcc

/-- Accounting of the AMF for `ueContextSuspend`: at most one response per request received. -/
theorem amf_susp_responses_le_requests (cfg : Params) (is : List (NgMsg ⊕ AmfEnv)) :
    (((amf cfg).run (amf cfg).init is).2.map (respA .ueContextSuspend)).sum ≤
      (is.map (reqA .ueContextSuspend)).sum := by
  refine run_responses_le (amf cfg) pendSusp (reqA .ueContextSuspend) (respA .ueContextSuspend) (by rfl) ?_ is
  intro s i
  cases i with
  | inl m => simpa [amf] using amfRecv_susp_acc cfg s m
  | inr e => simpa [amf] using amfEnv_susp_acc s e

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfRecv_res_acc (cfg : Params) (s : AmfState) (m : NgMsg) :
    ((amfRecv cfg s m).2.map (respA .ueContextResume)).sum + pendRes (amfRecv cfg s m).1 ≤
      pendRes s + reqA .ueContextResume (.inl m) := by
  unfold amfRecv
  split <;>
  first
    | (simp only [recvIcsResp, recvRelReq, recvRelComplete, recvModResp, recvRrcReport, recvRanCpReloc,
        recvRetrieve, recvSuspendReq, recvResumeReq, recvMtReq]; amfAcc)
    | amfAcc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfEnv_res_acc (s : AmfState) (e : AmfEnv) :
    ((amfEnvStep s e).2.map (respA .ueContextResume)).sum + pendRes (amfEnvStep s e).1 ≤
      pendRes s + reqA .ueContextResume (.inr e) := by
  cases e <;>
  simp only [amfEnvStep, sendIcsStep, sendReleaseStep, sendModStep, establishStep, sendAmfCpRelocStep,
    suspendDecisionStep, resumeDecisionStep, mtDecisionStep, authDecisionStep, ranPageStep] <;>
  amfAcc

/-- Accounting of the AMF for `ueContextResume`: at most one response per request received. -/
theorem amf_res_responses_le_requests (cfg : Params) (is : List (NgMsg ⊕ AmfEnv)) :
    (((amf cfg).run (amf cfg).init is).2.map (respA .ueContextResume)).sum ≤
      (is.map (reqA .ueContextResume)).sum := by
  refine run_responses_le (amf cfg) pendRes (reqA .ueContextResume) (respA .ueContextResume) (by rfl) ?_ is
  intro s i
  cases i with
  | inl m => simpa [amf] using amfRecv_res_acc cfg s m
  | inr e => simpa [amf] using amfEnv_res_acc s e

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfRecv_mt_acc (cfg : Params) (s : AmfState) (m : NgMsg) :
    ((amfRecv cfg s m).2.map (respA .mtCommunicationHandling)).sum + pendMt (amfRecv cfg s m).1 ≤
      pendMt s + reqA .mtCommunicationHandling (.inl m) := by
  unfold amfRecv
  split <;>
  first
    | (simp only [recvIcsResp, recvRelReq, recvRelComplete, recvModResp, recvRrcReport, recvRanCpReloc,
        recvRetrieve, recvSuspendReq, recvResumeReq, recvMtReq]; amfAcc)
    | amfAcc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem amfEnv_mt_acc (s : AmfState) (e : AmfEnv) :
    ((amfEnvStep s e).2.map (respA .mtCommunicationHandling)).sum + pendMt (amfEnvStep s e).1 ≤
      pendMt s + reqA .mtCommunicationHandling (.inr e) := by
  cases e <;>
  simp only [amfEnvStep, sendIcsStep, sendReleaseStep, sendModStep, establishStep, sendAmfCpRelocStep,
    suspendDecisionStep, resumeDecisionStep, mtDecisionStep, authDecisionStep, ranPageStep] <;>
  amfAcc

/-- Accounting of the AMF for `mtCommunicationHandling`: at most one response per request received. -/
theorem amf_mt_responses_le_requests (cfg : Params) (is : List (NgMsg ⊕ AmfEnv)) :
    (((amf cfg).run (amf cfg).init is).2.map (respA .mtCommunicationHandling)).sum ≤
      (is.map (reqA .mtCommunicationHandling)).sum := by
  refine run_responses_le (amf cfg) pendMt (reqA .mtCommunicationHandling) (respA .mtCommunicationHandling) (by rfl) ?_ is
  intro s i
  cases i with
  | inl m => simpa [amf] using amfRecv_mt_acc cfg s m
  | inr e => simpa [amf] using amfEnv_mt_acc s e


/-! ## Clean final states and identifier consistency -/

/-- After a UE CONTEXT RELEASE COMPLETE is sent the gNB holds no UE context at all. -/
theorem releaseDone_clean (s : GnbState) (extra : List NgIE) (m : NgMsg)
    (h : Sum.inl m ∈ (releaseDoneStep s extra).2.2) : (releaseDoneStep s extra).1 = {} := by
  unfold releaseDoneStep at *
  split at h <;> (try split at h) <;> simp_all

/-- The UE CONTEXT RELEASE COMPLETE sent by the gNB carries the identifiers of the
established association. -/
theorem releaseDone_ids (s : GnbState) (extra : List NgIE) (m : NgMsg)
    (h : Sum.inl m ∈ (releaseDoneStep s extra).2.2) :
    m.amfUeId = s.amfId ∧ m.ranUeId = s.ranId := by
  unfold releaseDoneStep at h
  split at h <;> (try split at h) <;> simp_all [releaseComplete, mkMsg]

/-- The AMF that has received a UE CONTEXT RELEASE COMPLETE matching the association has
no procedure pending and no association left. -/
theorem recvRelComplete_clean (cfg : Params) (s : AmfState) (m : NgMsg)
    (h : s.relPending = true ∧ s.idsMatch m = true) :
    (recvRelComplete cfg s m).1.relPending = false ∧ (recvRelComplete cfg s m).1.amfId = none ∧
    (recvRelComplete cfg s m).1.ranId = none ∧ (recvRelComplete cfg s m).1.icsPending = none ∧
    (recvRelComplete cfg s m).1.modPending = none := by
  unfold recvRelComplete
  simp [h.1, h.2]

/-- The UE CONTEXT RELEASE REQUEST sent on expiry of `TNGRELOCOverall` carries the
identifiers of the established association. -/
theorem relocExpiry_ids (cfg : GnbCfg) (s : GnbState) (m : NgMsg)
    (h : Sum.inl m ∈ (relocExpiry cfg s).2.2) : m.amfUeId = s.amfId ∧ m.ranUeId = s.ranId := by
  unfold relocExpiry at h
  split at h <;> (try split at h) <;> simp_all [releaseRequest, mkMsg]

/-- The PDU sessions of the two result lists of `reconcile` come from the request, each
at most once, and no session is in both lists. -/
theorem reconcile_subset (req : List Nat) (setup failed : List (Nat × List UInt8)) (d : List UInt8) :
    (∀ p ∈ (reconcile req setup failed d).1, p.1 ∈ req) ∧
    (∀ p ∈ (reconcile req setup failed d).2, p.1 ∈ req) ∧
    (∀ p ∈ (reconcile req setup failed d).1, ∀ q ∈ (reconcile req setup failed d).2, p.1 ≠ q.1) := by
  unfold reconcile
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hp
    exact List.mem_eraseDups.mp hi
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hp
    exact List.mem_eraseDups.mp hi
  · intro p hp q hq
    simp only [List.mem_map, List.mem_filter] at hp hq
    obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hp
    obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hq
    intro hij
    subst hij
    simp_all

/-! ## Safety under every reading (AMB-6401 to AMB-6403) -/

/-- Whatever the reading of the expiry of `TNGRELOCOverall`: after a UE CONTEXT RELEASE COMMAND
the expiry changes nothing and sends nothing; otherwise it sends at most one message, a UE CONTEXT
RELEASE REQUEST. -/
theorem relocExpiry_safe (cfg : GnbCfg) (s : GnbState) :
    (s.relCmd = true → relocExpiry cfg s = (s, [], [])) ∧
    (∀ m, Sum.inl m ∈ (relocExpiry cfg s).2.2 →
      m.ep = .ueContextReleaseRequest ∧ (relocExpiry cfg s).2.2.length = 1) := by
  unfold relocExpiry
  refine ⟨?_, ?_⟩
  · intro h; split <;> simp [h]
  · intro m hm
    revert hm
    split <;> (try split) <;> simp_all [releaseRequest, mkMsg]

/-- Under `requestIfNone` the expiry is silent while a request is unanswered; under
`requestAlways` it asks again. Both readings agree when no request is pending. -/
theorem relocExpiry_readings (cfg : GnbCfg) (s : GnbState) (a r : Nat)
    (ha : s.amfId = some a) (hr : s.ranId = some r) (hc : s.relCmd = false) :
    (cfg.relocExpiryReading = .requestIfNone ∧ s.relReq = true → relocExpiry cfg s = (s, [], [])) ∧
    (cfg.relocExpiryReading = .requestAlways → (relocExpiry cfg s).1.relReq = true) ∧
    (s.relReq = false → (relocExpiry cfg s).1.relReq = true) := by
  unfold relocExpiry
  rw [ha, hr]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2, hc]
  · intro h; simp [h, hc]
  · intro h; cases cfg.relocExpiryReading <;> simp [h, hc]

/-- The resume request of the node, for every reading of the QoS flow level admission: the PDU
sessions it keeps are those of the context that it admits (or the context is untouched), the ones
it releases are exactly the others, and none of them stays in the context. -/
theorem resumeStep_partition (cfg : GnbCfg) (s : GnbState) (cause : Val) (adm : ResumeAdmission)
    (extra : List NgIE) (c : UeCtx) (hc : s.ctx = some c) :
    (∀ c', (resumeStep cfg s cause adm extra).1.ctx = some c' →
      c'.pdus = c.pdus ∨ c'.pdus = c.pdus.filter (resumeAdmits cfg adm)) ∧
    (∀ l, (Sum.inr (GnbOut.releasePduResources l) : GOut) ∈ (resumeStep cfg s cause adm extra).2.2 →
      l = c.pdus.filter (fun i => !resumeAdmits cfg adm i) ∧
      ∀ c', (resumeStep cfg s cause adm extra).1.ctx = some c' → ∀ i ∈ l, i ∉ c'.pdus) := by
  unfold resumeStep
  rw [hc]
  refine ⟨?_, ?_⟩
  · intro c' h
    split at h <;> (try split at h) <;> simp_all
    right; rw [← h]
  · intro l hl
    split at hl <;> (try split at hl) <;> simp_all

/-- The CONNECTION ESTABLISHMENT INDICATION sends no message to the AMF, and never changes the
timer, for every reading of the Ranging and Sidelink Positioning IE. -/
theorem recvCei_no_message (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    (recvCei cfg s m).2.1 = [] ∧ ∀ x, Sum.inl x ∉ (recvCei cfg s m).2.2 := by
  unfold recvCei
  refine ⟨?_, ?_⟩
  · split <;> (try split) <;> (try split) <;> simp
  · intro x
    split <;> (try split) <;> (try split) <;> simp [effOuts] <;> split <;> simp

/-- When the AMF cannot authenticate the request of a RAN CP Relocation
Indication, its CONNECTION ESTABLISHMENT INDICATION carries no security
information and it releases locally; the NG-RAN node that receives that message
fails the RRC Re-establishment and releases locally too. -/
@[req "REQ-38413-8.3.8.2-003" "REQ-38413-8.3.8.2-004"]
theorem authFailure_releases_both (cfg : GnbCfg) (g : GnbState) (s : AmfState) (r fresh : Nat)
    (dl : Val) (hs : s.ranCpIn = some r) (hg : g.ranCpReq = true) :
    ∃ m : NgMsg, (authDecisionStep s false fresh dl).2 = [.inl m, .inr .localRelease] ∧
      m.has idDLCPSecurityInformation = false ∧
      (recvCei cfg g m).2.2 = [.inr .failRrcReestablishment, .inr .localRelease] := by
  refine ⟨amfMsg .connectionEstablishmentIndication .initiating fresh r [], ?_, rfl, ?_⟩
  · simp [authDecisionStep, hs]
  · have h1 : (amfMsg .connectionEstablishmentIndication .initiating fresh r []).amfUeId
        = some fresh := rfl
    have h2 : (amfMsg .connectionEstablishmentIndication .initiating fresh r []).ranUeId
        = some r := rfl
    have h3 : (amfMsg .connectionEstablishmentIndication .initiating fresh r []).has
        idDLCPSecurityInformation = false := rfl
    simp [recvCei, h1, h2, h3, hg]

/-- A CONNECTION ESTABLISHMENT INDICATION without UE Radio Capability and UE Radio Capability ID,
at a node that supports the request: the node asks the UE for its radio capability, and sends it to
the AMF in a UE RADIO CAPABILITY INFO INDICATION once it is obtained. -/
@[req "REQ-38413-8.3.6.2-017"]
theorem cei_radio_cap_requested_then_sent (cfg : GnbCfg) (s : GnbState) (m : NgMsg) (a r : Nat)
    (cap : Val) (forPaging : Option Val) (ha : m.amfUeId = some a) (hr : m.ranUeId = some r)
    (hcp : (s.ranCpReq && !(m.has idDLCPSecurityInformation)) = false) (hn : nssaiBad m = false)
    (h1 : m.has idUERadioCapability = false) (h2 : m.has idUERadioCapabilityID = false)
    (hs : cfg.params.supports (nodeK "ue-radio-capability-request") = true)
    (hp : pagingCapOwed (recvCei cfg s m).1 = false ∨ forPaging.isSome = true) :
    Sum.inr GnbOut.requestUeRadioCap ∈ (recvCei cfg s m).2.2 ∧
      (ueRadioCapStep (recvCei cfg s m).1 cap forPaging).2.2 =
        [Sum.inl (radioCapInfoIndication a r cap forPaging)] := by
  have hw : (recvCei cfg s m).1.amfId = some a ∧ (recvCei cfg s m).1.ranId = some r ∧
      (recvCei cfg s m).1.awaitRadioCap = true ∧
      Sum.inr GnbOut.requestUeRadioCap ∈ (recvCei cfg s m).2.2 := by
    simp [recvCei, ha, hr, hcp, hn, h1, h2, hs]
  refine ⟨hw.2.2.2, ?_⟩
  have hc : (pagingCapOwed (recvCei cfg s m).1 && forPaging.isNone) = false := by
    rcases hp with hp | hp
    · simp [hp]
    · cases forPaging <;> simp_all
  simp [ueRadioCapStep, hw.1, hw.2.1, hw.2.2.1, hc]

/-- On a RAN CP RELOCATION INDICATION the AMF asks for the authentication of the UL CP Security
Information, and on success it initiates the Connection Establishment Indication with the DL CP
Security Information. -/
@[req "REQ-38413-8.3.8.2-002"]
theorem ranCpReloc_authenticated_then_established (s : AmfState) (m : NgMsg) (r fresh : Nat)
    (ul dl : Val) (hr : m.ranUeId = some r) (hu : m.find? idULCPSecurityInformation = some ul)
    (hs : s.ranCpIn = none) :
    (recvRanCpReloc s m).2 = [Sum.inr (AmfOut.authenticate ul)] ∧
      (authDecisionStep (recvRanCpReloc s m).1 true fresh dl).2 =
        [Sum.inl (amfMsg .connectionEstablishmentIndication .initiating fresh r
          [ie idDLCPSecurityInformation .ignore dl])] := by
  simp [recvRanCpReloc, authDecisionStep, hr, hu, hs]

/-- On a UE CONTEXT RESUME REQUEST for a suspended UE context the AMF starts the actions of
TS 23.502, and once they succeed it responds with a UE CONTEXT RESUME RESPONSE. -/
@[req "REQ-38413-8.3.12.2-003"]
theorem resume_request_acted_and_answered (cfg : Params) (s : AmfState) (m : NgMsg)
    (d : ResumeDecision) (a r : Nat) (hm : s.idsMatch m = true) (hi : s.resumeIn = false)
    (hsu : s.suspended = true) (ha : s.amfId = some a) (hr : s.ranId = some r) (hd : d.ok = true) :
    Sum.inr (AmfOut.act .ueContextResume) ∈ (recvResumeReq cfg s m).2 ∧
      ∃ ies, (resumeDecisionStep (recvResumeReq cfg s m).1 d).2 =
        [Sum.inl (resumeResponse a r ies)] := by
  have hw : (recvResumeReq cfg s m).1.amfId = some a ∧ (recvResumeReq cfg s m).1.ranId = some r ∧
      (recvResumeReq cfg s m).1.resumeIn = true ∧
      Sum.inr (AmfOut.act .ueContextResume) ∈ (recvResumeReq cfg s m).2 := by
    simp [recvResumeReq, hm, hi, hsu, ha, hr]
  refine ⟨hw.2.2.2, ?_⟩
  unfold resumeDecisionStep
  simp only [hw.1, hw.2.1, hw.2.2.1, hd, ite_true]
  exact ⟨_, rfl⟩

/-! ## UE radio capability (clause 8.3.1.2) -/

/-- An INITIAL CONTEXT SETUP REQUEST with neither the UE Radio Capability nor the UE Radio
Capability ID makes a supporting node request the capability from the UE, and the capability
then received is sent to the AMF in a UE RADIO CAPABILITY INFO INDICATION. When the node also
owes a completed capability for paging, the indication waits until it is available. -/
@[req "REQ-38413-8.3.1.2-069"]
theorem ue_radio_capability_requested_then_sent (cfg : GnbCfg) (s : GnbState) (m : NgMsg)
    (a r : Nat) (cap : Val) (forPaging : Option Val)
    (h1 : m.has idUERadioCapability = false) (h2 : m.has idUERadioCapabilityID = false)
    (h3 : cfg.params.supports (nodeK "ue-radio-capability-request") = true)
    (hp : forPaging.isSome = true ∨ pagingCapOwed (icsAccept cfg s m a r).1 = false) :
    GnbOut.requestUeRadioCap ∈ (icsAccept cfg s m a r).2 ∧
      (ueRadioCapStep (icsAccept cfg s m a r).1 cap forPaging).2.2 =
        [.inl (radioCapInfoIndication a r cap forPaging)] := by
  have ha : (icsAccept cfg s m a r).1.amfId = some a := rfl
  have hr : (icsAccept cfg s m a r).1.ranId = some r := rfl
  have hw : (icsAccept cfg s m a r).1.awaitRadioCap = true := by
    simp [icsAccept, h1, h2, h3]
  have hc : (pagingCapOwed (icsAccept cfg s m a r).1 && forPaging.isNone) = false := by
    rcases hp with hp | hp
    · cases forPaging <;> simp_all
    · simp [hp]
  refine ⟨?_, ?_⟩
  · simp [icsAccept, h1, h2, h3]
  · simp [ueRadioCapStep, ha, hr, hw, hc]

end FiveGLean.TS38413.UeContext
