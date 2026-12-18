/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.UeContextGate

/-!
# Static facts about the messages of the group and the release handshake (handler level)

* `GStat`: what a message sent by the NG-RAN node looks like: which identifiers it carries; the only
  message of the UE CONTEXT RELEASE procedure it sends is the UE CONTEXT RELEASE COMPLETE, and it
  sends it only from `releaseDoneStep`, which leaves the node with no state at all.
* `AStat`: the same for the AMF.
* `AmfBoth`: the AMF holds both identifiers or none.
* the accounting of the commands of the AMF against the completes it receives.
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

/-- Static shape of a message sent by the NG-RAN node. -/
def GStat (y : NgMsg) : Prop :=
  (y.ep = .rancpRelocationIndication → y.amfUeId = none ∧ y.ranUeId.isSome = true) ∧
  (y.ep = .retrieveUEInformation → y.amfUeId = none ∧ y.ranUeId = none) ∧
  (y.ep ≠ .rancpRelocationIndication → y.ep ≠ .retrieveUEInformation →
    y.amfUeId.isSome = true ∧ y.ranUeId.isSome = true) ∧
  (y.ep = .ueContextRelease → y.kind = .successful)

/-- The release complete: only from `releaseDoneStep`, which resets the node. -/
def GRel (s s' : GnbState) (i : NgMsg ⊕ GnbEnv) (os : List (NgMsg ⊕ GnbOut)) : Prop :=
  ∀ y, Sum.inl y ∈ os → y.ep = .ueContextRelease →
    (∃ x, i = .inr (.releaseDone x)) ∧ s' = {} ∧ s.relCmd = true ∧
    y.amfUeId = s.amfId ∧ y.ranUeId = s.ranId

def GStatOk (s s' : GnbState) (i : NgMsg ⊕ GnbEnv) (os : List (NgMsg ⊕ GnbOut)) : Prop :=
  (∀ y, Sum.inl y ∈ os → GStat y) ∧ GRel s s' i os

macro "gstat" : tactic =>
  `(tactic| (
    repeat' split
    all_goals (try dsimp only)
    all_goals (try (repeat' split))
    all_goals simp_all [GStatOk, GStat, GRel, mkMsg, effOuts, releaseRequest, releaseComplete,
      icsFailure, modFailure, icsResponse, modResponse, rrcReport, radioCapInfoIndication,
      ranCpRelocation, retrieveUeInfo, suspendRequest, resumeRequest, mtRequest]))

theorem recvIcs_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvIcs cfg s m).1 (.inl m) (recvIcs cfg s m).2.2 := by
  have := icsAccept_state cfg s m
  unfold recvIcs; gstat
theorem icsResultStep_stat (cfg : GnbCfg) (s : GnbState) (r : IcsResult) :
    GStatOk s (icsResultStep cfg s r).1 (.inr (.icsResult r)) (icsResultStep cfg s r).2.2 := by
  unfold icsResultStep; gstat
theorem requestReleaseStep_stat (s : GnbState) (c : Cause) (p : List (Nat × List UInt8)) (g : Bool)
    (ps : Option Val) :
    GStatOk s (requestReleaseStep s c p g ps).1 (.inr (.requestRelease c p g ps))
      (requestReleaseStep s c p g ps).2.2 := by
  unfold requestReleaseStep; gstat
theorem recvRelCmd_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvRelCmd s m).1 (.inl m) (recvRelCmd s m).2.2 := by
  unfold recvRelCmd; gstat
theorem releaseDoneStep_stat (s : GnbState) (x : List NgIE) :
    GStatOk s (releaseDoneStep s x).1 (.inr (.releaseDone x)) (releaseDoneStep s x).2.2 := by
  unfold releaseDoneStep; gstat
theorem modResultStep_stat (cfg : GnbCfg) (s : GnbState) (r : ModResult) :
    GStatOk s (modResultStep cfg s r).1 (.inr (.modResult r)) (modResultStep cfg s r).2.2 := by
  unfold modResultStep; gstat

theorem rrcStateStep_stat (s : GnbState) (st : RrcState) (u : Val) :
    GStatOk s (rrcStateStep s st u).1 (.inr (.rrcStateChange st u)) (rrcStateStep s st u).2.2 := by
  unfold rrcStateStep; gstat

theorem recvCei_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvCei cfg s m).1 (.inl m) (recvCei cfg s m).2.2 := by
  unfold recvCei; gstat

theorem ueRadioCapStep_stat (s : GnbState) (c : Val) (f : Option Val) :
    GStatOk s (ueRadioCapStep s c f).1 (.inr (.ueRadioCap c f)) (ueRadioCapStep s c f).2.2 := by
  unfold ueRadioCapStep; gstat

theorem recvAmfCpReloc_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvAmfCpReloc cfg s m).1 (.inl m) (recvAmfCpReloc cfg s m).2.2 := by
  unfold recvAmfCpReloc; gstat

theorem ranCpRelocStep_stat (s : GnbState) (ran : Nat) (a b c d : Val) :
    GStatOk s (ranCpRelocStep s ran a b c d).1 (.inr (.ranCpReloc ran a b c d))
      (ranCpRelocStep s ran a b c d).2.2 := by
  unfold ranCpRelocStep; gstat

theorem retrieveUeInfoStep_stat (s : GnbState) (v : Val) :
    GStatOk s (retrieveUeInfoStep s v).1 (.inr (.retrieveUeInfo v)) (retrieveUeInfoStep s v).2.2 := by
  unfold retrieveUeInfoStep; gstat

theorem recvUeInfo_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvUeInfo cfg s m).1 (.inl m) (recvUeInfo cfg s m).2.2 := by
  unfold recvUeInfo; gstat

theorem suspendStep_stat (s : GnbState) (x : List NgIE) :
    GStatOk s (suspendStep s x).1 (.inr (.suspend x)) (suspendStep s x).2.2 := by
  unfold suspendStep; gstat

theorem recvSuspendResp_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvSuspendResp s m).1 (.inl m) (recvSuspendResp s m).2.2 := by
  unfold recvSuspendResp; gstat

theorem recvSuspendFail_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvSuspendFail s m).1 (.inl m) (recvSuspendFail s m).2.2 := by
  unfold recvSuspendFail; gstat

theorem resumeStep_stat (cfg : GnbCfg) (s : GnbState) (c : Val) (adm : ResumeAdmission)
    (x : List NgIE) :
    GStatOk s (resumeStep cfg s c adm x).1 (.inr (.resume c adm x)) (resumeStep cfg s c adm x).2.2 := by
  unfold resumeStep; gstat

theorem recvResumeResp_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvResumeResp cfg s m).1 (.inl m) (recvResumeResp cfg s m).2.2 := by
  unfold recvResumeResp; gstat

theorem recvResumeFail_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvResumeFail s m).1 (.inl m) (recvResumeFail s m).2.2 := by
  unfold recvResumeFail; gstat

theorem mtStep_stat (s : GnbState) (a : FiveGAction) (pl : Val) (p : List (Nat × List UInt8)) :
    GStatOk s (mtStep s a pl p).1 (.inr (.mtComm a pl p)) (mtStep s a pl p).2.2 := by
  unfold mtStep; gstat

theorem recvMtResp_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvMtResp s m).1 (.inl m) (recvMtResp s m).2.2 := by
  unfold recvMtResp; gstat

theorem recvMtFail_stat (s : GnbState) (m : NgMsg) :
    GStatOk s (recvMtFail s m).1 (.inl m) (recvMtFail s m).2.2 := by
  unfold recvMtFail; gstat

theorem recvRanPaging_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvRanPaging cfg s m).1 (.inl m) (recvRanPaging cfg s m).2.2 := by
  unfold recvRanPaging; gstat

theorem ueReturnedStep_stat (tc : TCtx Tm) (s : GnbState) :
    GStatOk s (ueReturnedStep tc s).1 (.inr .ueReturned) (ueReturnedStep tc s).2.2 := by
  unfold ueReturnedStep; gstat

theorem recvMod_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (recvMod cfg s m).1 (.inl m) (recvMod cfg s m).2.2 := by
  unfold recvMod; gstat

theorem gnbRecv_stat (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GStatOk s (gnbRecv cfg s m).1 (.inl m) (gnbRecv cfg s m).2.2 := by
  unfold gnbRecv
  split
  · exact recvIcs_stat cfg s m
  · exact recvRelCmd_stat s m
  · exact recvMod_stat cfg s m
  · exact recvCei_stat cfg s m
  · exact recvAmfCpReloc_stat cfg s m
  · exact recvUeInfo_stat cfg s m
  · exact recvRanPaging_stat cfg s m
  · exact recvSuspendResp_stat s m
  · exact recvSuspendFail_stat s m
  · exact recvResumeResp_stat cfg s m
  · exact recvResumeFail_stat s m
  · exact recvMtResp_stat s m
  · exact recvMtFail_stat s m
  · gstat

theorem gnbEnv_stat (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) (e : GnbEnv) :
    GStatOk s (gnbEnvStep cfg tc s e).1 (.inr e) (gnbEnvStep cfg tc s e).2.2 := by
  cases e
  · simp only [gnbEnvStep]; gstat
  · simp only [gnbEnvStep]; gstat
  · exact icsResultStep_stat cfg s _
  · exact requestReleaseStep_stat s _ _ _ _
  · exact releaseDoneStep_stat s _
  · exact modResultStep_stat cfg s _
  · exact rrcStateStep_stat s _ _
  · simp only [gnbEnvStep]; gstat
  · exact ueReturnedStep_stat tc s
  · exact ueRadioCapStep_stat s _ _
  · exact suspendStep_stat s _
  · exact resumeStep_stat cfg s _ _ _
  · exact mtStep_stat s _ _ _
  · exact ranCpRelocStep_stat s _ _ _ _ _
  · exact retrieveUeInfoStep_stat s _

theorem gnb_step_stat (cfg : GnbCfg) (ord : ExpiryOrder Tm) (s : TState GnbState Tm)
    (i : NgMsg ⊕ GnbEnv) :
    GStatOk s.st ((gnb cfg ord).step s i).1.st i ((gnb cfg ord).step s i).2 := by
  cases i with
  | inl m =>
    simpa [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
      TimedMachine.react, gnbTimed] using gnbRecv_stat cfg s.st m
  | inr e =>
    cases e
    case tick =>
      have h := expiries_tick cfg ((s.timers.tick ord s.now).2) []
        { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
      obtain ⟨a1, a2, a3, a4, a5⟩ := h
      simp only [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleExpiries]
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := a5 y hy
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; rw [c3] at h; cases h
        · intro h; rw [c3] at h; cases h
        · intro _ _; exact ⟨c5, c6⟩
        · intro h; rw [c3] at h; cases h
      · intro y hy hep
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := a5 y hy
        rw [c3] at hep; cases hep
    all_goals
      first
        | (simpa [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
            TimedMachine.react, gnbTimed] using gnbEnv_stat cfg ⟨s.timers, s.now⟩ s.st _)

/-! ## The AMF -/

/-- Static shape of a message sent by the AMF in a state that holds both identifiers or none: it
carries both, the only message of the UE CONTEXT RELEASE procedure it sends is the command. -/
def AStat (y : NgMsg) : Prop :=
  (y.ep = .ueInformationTransfer → y.amfUeId = none ∧ y.ranUeId = none) ∧
  (y.ep ≠ .ueInformationTransfer → y.amfUeId.isSome = true ∧ y.ranUeId.isSome = true) ∧
  (y.ep = .ueContextRelease → y.kind = .initiating)

/-- 1 for a command of the release procedure sent as an output of the AMF. -/
def cmdO : NgMsg ⊕ AmfOut → Nat
  | .inl m => reqN .ueContextRelease m
  | .inr _ => 0

/-- 1 for a response of the release procedure received as an input of the AMF. -/
def cmpI : NgMsg ⊕ AmfEnv → Nat
  | .inl m => respN .ueContextRelease m
  | .inr _ => 0

def relP (s : AmfState) : Nat := if s.relPending then 1 else 0

theorem cmdO_eff_comp :
    (cmdO ∘ fun e => (Sum.inr (AmfOut.eff e) : NgMsg ⊕ AmfOut)) = fun _ => 0 := by
  funext e; rfl

def AStatOk (s s' : AmfState) (i : NgMsg ⊕ AmfEnv) (os : List (NgMsg ⊕ AmfOut)) : Prop :=
  (s.amfId.isSome = s.ranId.isSome → ∀ y, Sum.inl y ∈ os → AStat y) ∧
  (s.amfId.isSome = s.ranId.isSome → s'.amfId.isSome = s'.ranId.isSome) ∧
  (os.map cmdO).sum + relP s ≤ cmpI i + relP s'

macro "astat" : tactic =>
  `(tactic| (
    repeat' split
    all_goals (try dsimp only)
    all_goals (try (repeat' split))
    all_goals simp_all [AStatOk, AStat, mkMsg, amfMsg, releaseCommand, suspendFailure,
      resumeFailure, mtFailure, suspendResponse, resumeResponse, mtResponse, ueInfoTransfer,
      aEffOuts, cmdO, cmpI, reqN, respN, relP, AmfState.idsMatch, AmfState.up, cmdO_eff_comp, sum_map_zero', List.map_append,
      List.sum_append]
    all_goals try omega))

theorem recvIcsResp_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvIcsResp s m).1 (.inl m) (recvIcsResp s m).2 := by
  unfold recvIcsResp; astat

theorem recvRelReq_stat (cfg : Params) (s : AmfState) (m : NgMsg) :
    AStatOk s (recvRelReq cfg s m).1 (.inl m) (recvRelReq cfg s m).2 := by
  unfold recvRelReq; astat
theorem recvRelComplete_stat (cfg : Params) (s : AmfState) (m : NgMsg)
    (hm : m.ep = .ueContextRelease ∧ m.kind = .successful) :
    AStatOk s (recvRelComplete cfg s m).1 (.inl m) (recvRelComplete cfg s m).2 := by
  unfold recvRelComplete; astat
theorem recvModResp_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvModResp s m).1 (.inl m) (recvModResp s m).2 := by
  unfold recvModResp; astat
theorem recvRrcReport_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvRrcReport s m).1 (.inl m) (recvRrcReport s m).2 := by
  unfold recvRrcReport; astat
theorem recvRanCpReloc_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvRanCpReloc s m).1 (.inl m) (recvRanCpReloc s m).2 := by
  unfold recvRanCpReloc; astat
theorem recvRetrieve_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvRetrieve s m).1 (.inl m) (recvRetrieve s m).2 := by
  unfold recvRetrieve; astat
theorem recvSuspendReq_stat (cfg : Params) (s : AmfState) (m : NgMsg) :
    AStatOk s (recvSuspendReq cfg s m).1 (.inl m) (recvSuspendReq cfg s m).2 := by
  unfold recvSuspendReq; astat
theorem recvResumeReq_stat (cfg : Params) (s : AmfState) (m : NgMsg) :
    AStatOk s (recvResumeReq cfg s m).1 (.inl m) (recvResumeReq cfg s m).2 := by
  unfold recvResumeReq; astat
theorem recvMtReq_stat (s : AmfState) (m : NgMsg) :
    AStatOk s (recvMtReq s m).1 (.inl m) (recvMtReq s m).2 := by
  unfold recvMtReq; astat

theorem amfRecv_stat (cfg : Params) (s : AmfState) (m : NgMsg) :
    AStatOk s (amfRecv cfg s m).1 (.inl m) (amfRecv cfg s m).2 := by
  unfold amfRecv
  split
  · exact recvIcsResp_stat s m
  · exact recvIcsResp_stat s m
  · exact recvRelReq_stat cfg s m
  · exact recvRelComplete_stat cfg s m (by simp_all)
  · exact recvModResp_stat s m
  · exact recvModResp_stat s m
  · exact recvRrcReport_stat s m
  · exact recvRanCpReloc_stat s m
  · exact recvRetrieve_stat s m
  · exact recvSuspendReq_stat cfg s m
  · exact recvResumeReq_stat cfg s m
  · exact recvMtReq_stat s m
  · astat
  · astat

theorem sendIcsStep_stat (s : AmfState) (f : Nat) (ies : List NgIE) (r g : Bool) (tv : TraceView) :
    AStatOk s (sendIcsStep s f ies r g tv).1 (.inr (.sendIcs f ies r g tv)) (sendIcsStep s f ies r g tv).2 := by
  unfold sendIcsStep; astat
theorem sendReleaseStep_stat (s : AmfState) (c : Cause) :
    AStatOk s (sendReleaseStep s c).1 (.inr (.sendRelease c)) (sendReleaseStep s c).2 := by
  unfold sendReleaseStep; astat
theorem sendModStep_stat (s : AmfState) (ies : List NgIE) :
    AStatOk s (sendModStep s ies).1 (.inr (.sendMod ies)) (sendModStep s ies).2 := by
  unfold sendModStep; astat
theorem establishStep_stat (s : AmfState) (f : Nat) (ies : List NgIE) :
    AStatOk s (establishStep s f ies).1 (.inr (.establishConn f ies)) (establishStep s f ies).2 := by
  unfold establishStep; astat
theorem sendAmfCpRelocStep_stat (s : AmfState) (ies : List NgIE) :
    AStatOk s (sendAmfCpRelocStep s ies).1 (.inr (.sendAmfCpReloc ies)) (sendAmfCpRelocStep s ies).2 := by
  unfold sendAmfCpRelocStep; astat
theorem suspendDecisionStep_stat (s : AmfState) (ok : Bool) (sec : Option Val) (c : Cause) :
    AStatOk s (suspendDecisionStep s ok sec c).1 (.inr (.suspendDecision ok sec c))
      (suspendDecisionStep s ok sec c).2 := by
  unfold suspendDecisionStep; astat
theorem resumeDecisionStep_stat (s : AmfState) (d : ResumeDecision) :
    AStatOk s (resumeDecisionStep s d).1 (.inr (.resumeDecision d)) (resumeDecisionStep s d).2 := by
  unfold resumeDecisionStep; astat
theorem mtDecisionStep_stat (s : AmfState) (ok : Bool) (c : Cause) :
    AStatOk s (mtDecisionStep s ok c).1 (.inr (.mtDecision ok c)) (mtDecisionStep s ok c).2 := by
  unfold mtDecisionStep; astat
theorem authDecisionStep_stat (s : AmfState) (ok : Bool) (f : Nat) (dl : Val) :
    AStatOk s (authDecisionStep s ok f dl).1 (.inr (.authDecision ok f dl)) (authDecisionStep s ok f dl).2 := by
  unfold authDecisionStep; astat
theorem ranPageStep_stat (s : AmfState) (ies : List NgIE) :
    AStatOk s (ranPageStep s ies).1 (.inr (.ranPage ies)) (ranPageStep s ies).2 := by
  unfold ranPageStep; astat

theorem amfEnv_stat (s : AmfState) (e : AmfEnv) :
    AStatOk s (amfEnvStep s e).1 (.inr e) (amfEnvStep s e).2 := by
  cases e
  · simp only [amfEnvStep]; astat
  · exact sendIcsStep_stat s _ _ _ _ _
  · exact sendReleaseStep_stat s _
  · exact sendModStep_stat s _
  · exact establishStep_stat s _ _
  · exact sendAmfCpRelocStep_stat s _
  · simp only [amfEnvStep]; astat
  · exact suspendDecisionStep_stat s _ _ _
  · exact resumeDecisionStep_stat s _
  · exact mtDecisionStep_stat s _ _
  · exact authDecisionStep_stat s _ _ _
  · exact ranPageStep_stat s _
  · simp only [amfEnvStep]; astat
  · simp only [amfEnvStep]; astat

theorem amf_step_stat (cfg : Params) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    AStatOk s ((amf cfg).step s i).1 i ((amf cfg).step s i).2 := by
  cases i with
  | inl m => exact amfRecv_stat cfg s m
  | inr e => exact amfEnv_stat s e

end FiveGLean.TS38413.Composition.UeCtx
