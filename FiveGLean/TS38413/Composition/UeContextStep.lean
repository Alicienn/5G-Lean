/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Theorems
import FiveGLean.TS38413.Composition.Net

/-!
# One step of the UE context machines: where identifiers come from

Handler level facts about `gnbRecv`, `gnbEnvStep`, `relocExpiry` (NG-RAN node) and `amfRecv`,
`amfEnvStep` (AMF), used by the composition proofs of `Composition/UeContext.lean`.
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

/-- The AMF UE NGAP ID of a New AMF UE NGAP ID IE, as the node reads it. -/
def newAmfOf (m : NgMsg) : Option Nat :=
  match m.find? idNewAMFUENGAPID with
  | some (.int n) => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- Where the AMF UE NGAP ID of the node state after a step, or of a message it sends, may come
from: the state before, absence, an earlier identifier, or the input. -/
def AmfSrcG (s : GnbState) (i : NgMsg ⊕ GnbEnv) (o : Option Nat) : Prop :=
  o = s.amfId ∨ o = none ∨ (∃ x ∈ s.oldAmfIds, o = some x) ∨
  (match i with
   | .inl m => o = m.amfUeId ∨
       (m.ep = .ueContextModification ∧ m.kind = .initiating ∧ o = newAmfOf m)
   | .inr (.attach a _) => o = some a
   | .inr _ => False)

def RanSrcG (s : GnbState) (i : NgMsg ⊕ GnbEnv) (o : Option Nat) : Prop :=
  o = s.ranId ∨ o = none ∨
  (match i with
   | .inl m => o = m.ranUeId
   | .inr (.attach _ r) => o = some r
   | .inr (.ranCpReloc ran _ _ _ _) => o = some ran
   | .inr _ => False)

/-- What a step of the node handlers does with identifiers. -/
def GOk (s s' : GnbState) (i : NgMsg ⊕ GnbEnv) (os : List (NgMsg ⊕ GnbOut)) : Prop :=
  AmfSrcG s i s'.amfId ∧ RanSrcG s i s'.ranId ∧
  (∀ x ∈ s'.oldAmfIds, x ∈ s.oldAmfIds ∨ s.amfId = some x) ∧
  (∀ y, Sum.inl y ∈ os → AmfSrcG s i y.amfUeId ∨ y.amfUeId = s'.amfId) ∧
  (∀ y, Sum.inl y ∈ os → RanSrcG s i y.ranUeId ∨ y.ranUeId = s'.ranId)

theorem icsAccept_state (cfg : GnbCfg) (s : GnbState) (m : NgMsg) (a r : Nat) :
    (icsAccept cfg s m a r).1.amfId = some a ∧ (icsAccept cfg s m a r).1.ranId = some r ∧
    (icsAccept cfg s m a r).1.oldAmfIds = s.oldAmfIds := by
  unfold icsAccept
  repeat' split
  all_goals simp_all

theorem headD_aux (l : List Nat) (a : Nat) :
    (l.head?.getD a = a ∨ l.head?.getD a ∈ l) ∨ l.head?.getD a = a := by
  cases l <;> simp

macro "gok" : tactic =>
  `(tactic| (
    repeat' split
    all_goals (try dsimp only)
    all_goals (try (repeat' split))
    all_goals simp_all [GOk, AmfSrcG, RanSrcG, newAmfOf, effOuts, releaseRequest, releaseComplete,
      mkMsg, icsFailure, modFailure, icsResponse, rrcReport, radioCapInfoIndication,
      ranCpRelocation, headD_aux, retrieveUeInfo, suspendRequest, resumeRequest, mtRequest, modResponse,
      GnbState.up]))

theorem recvIcs_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvIcs cfg s m).1 (.inl m) (recvIcs cfg s m).2.2 := by
  have h := icsAccept_state cfg s m
  unfold recvIcs
  gok
  done

theorem icsResultStep_ok (cfg : GnbCfg) (s : GnbState) (r : IcsResult) :
    GOk s (icsResultStep cfg s r).1 (.inr (.icsResult r)) (icsResultStep cfg s r).2.2 := by
  unfold icsResultStep; gok

theorem requestReleaseStep_ok (s : GnbState) (c : Cause) (p : List (Nat × List UInt8)) (g : Bool)
    (ps : Option Val) :
    GOk s (requestReleaseStep s c p g ps).1 (.inr (.requestRelease c p g ps))
      (requestReleaseStep s c p g ps).2.2 := by
  unfold requestReleaseStep; gok

theorem recvRelCmd_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvRelCmd s m).1 (.inl m) (recvRelCmd s m).2.2 := by
  unfold recvRelCmd; gok

theorem releaseDoneStep_ok (s : GnbState) (x : List NgIE) :
    GOk s (releaseDoneStep s x).1 (.inr (.releaseDone x)) (releaseDoneStep s x).2.2 := by
  unfold releaseDoneStep; gok

theorem relocExpiry_ok (cfg : GnbCfg) (s : GnbState) :
    GOk s (relocExpiry cfg s).1 (.inr .tick) (relocExpiry cfg s).2.2 := by
  unfold relocExpiry; gok

theorem ueReturnedStep_ok (tc : TCtx Tm) (s : GnbState) :
    GOk s (ueReturnedStep tc s).1 (.inr .ueReturned) (ueReturnedStep tc s).2.2 := by
  unfold ueReturnedStep; gok

theorem recvMod_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg)
    (hm : m.ep = .ueContextModification ∧ m.kind = .initiating) :
    GOk s (recvMod cfg s m).1 (.inl m) (recvMod cfg s m).2.2 := by
  unfold recvMod; gok
  intro x hx
  rcases hx with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem modResultStep_ok (cfg : GnbCfg) (s : GnbState) (r : ModResult) :
    GOk s (modResultStep cfg s r).1 (.inr (.modResult r)) (modResultStep cfg s r).2.2 := by
  unfold modResultStep; gok

theorem rrcStateStep_ok (s : GnbState) (st : RrcState) (u : Val) :
    GOk s (rrcStateStep s st u).1 (.inr (.rrcStateChange st u)) (rrcStateStep s st u).2.2 := by
  unfold rrcStateStep; gok

theorem recvCei_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvCei cfg s m).1 (.inl m) (recvCei cfg s m).2.2 := by
  unfold recvCei; gok

theorem ueRadioCapStep_ok (s : GnbState) (c : Val) (f : Option Val) :
    GOk s (ueRadioCapStep s c f).1 (.inr (.ueRadioCap c f)) (ueRadioCapStep s c f).2.2 := by
  unfold ueRadioCapStep; gok

theorem recvAmfCpReloc_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvAmfCpReloc cfg s m).1 (.inl m) (recvAmfCpReloc cfg s m).2.2 := by
  unfold recvAmfCpReloc; gok

theorem ranCpRelocStep_ok (s : GnbState) (ran : Nat) (a b c d : Val) :
    GOk s (ranCpRelocStep s ran a b c d).1 (.inr (.ranCpReloc ran a b c d))
      (ranCpRelocStep s ran a b c d).2.2 := by
  unfold ranCpRelocStep; gok

theorem retrieveUeInfoStep_ok (s : GnbState) (v : Val) :
    GOk s (retrieveUeInfoStep s v).1 (.inr (.retrieveUeInfo v)) (retrieveUeInfoStep s v).2.2 := by
  unfold retrieveUeInfoStep; gok

theorem recvUeInfo_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvUeInfo cfg s m).1 (.inl m) (recvUeInfo cfg s m).2.2 := by
  unfold recvUeInfo; gok

theorem suspendStep_ok (s : GnbState) (x : List NgIE) :
    GOk s (suspendStep s x).1 (.inr (.suspend x)) (suspendStep s x).2.2 := by
  unfold suspendStep; gok

theorem recvSuspendResp_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvSuspendResp s m).1 (.inl m) (recvSuspendResp s m).2.2 := by
  unfold recvSuspendResp; gok

theorem recvSuspendFail_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvSuspendFail s m).1 (.inl m) (recvSuspendFail s m).2.2 := by
  unfold recvSuspendFail; gok

theorem resumeStep_ok (cfg : GnbCfg) (s : GnbState) (c : Val) (adm : ResumeAdmission)
    (x : List NgIE) :
    GOk s (resumeStep cfg s c adm x).1 (.inr (.resume c adm x)) (resumeStep cfg s c adm x).2.2 := by
  unfold resumeStep; gok

theorem recvResumeResp_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvResumeResp cfg s m).1 (.inl m) (recvResumeResp cfg s m).2.2 := by
  unfold recvResumeResp; gok

theorem recvResumeFail_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvResumeFail s m).1 (.inl m) (recvResumeFail s m).2.2 := by
  unfold recvResumeFail; gok

theorem mtStep_ok (s : GnbState) (a : FiveGAction) (pl : Val) (p : List (Nat × List UInt8)) :
    GOk s (mtStep s a pl p).1 (.inr (.mtComm a pl p)) (mtStep s a pl p).2.2 := by
  unfold mtStep; gok

theorem recvMtResp_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvMtResp s m).1 (.inl m) (recvMtResp s m).2.2 := by
  unfold recvMtResp; gok

theorem recvMtFail_ok (s : GnbState) (m : NgMsg) :
    GOk s (recvMtFail s m).1 (.inl m) (recvMtFail s m).2.2 := by
  unfold recvMtFail; gok

theorem recvRanPaging_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (recvRanPaging cfg s m).1 (.inl m) (recvRanPaging cfg s m).2.2 := by
  unfold recvRanPaging; gok

theorem gnbRecv_ok (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    GOk s (gnbRecv cfg s m).1 (.inl m) (gnbRecv cfg s m).2.2 := by
  unfold gnbRecv
  split
  · exact recvIcs_ok cfg s m
  · exact recvRelCmd_ok s m
  · exact recvMod_ok cfg s m (by simp_all)
  · exact recvCei_ok cfg s m
  · exact recvAmfCpReloc_ok cfg s m
  · exact recvUeInfo_ok cfg s m
  · exact recvRanPaging_ok cfg s m
  · exact recvSuspendResp_ok s m
  · exact recvSuspendFail_ok s m
  · exact recvResumeResp_ok cfg s m
  · exact recvResumeFail_ok s m
  · exact recvMtResp_ok s m
  · exact recvMtFail_ok s m
  · gok

theorem gnbEnv_ok (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) (e : GnbEnv) :
    GOk s (gnbEnvStep cfg tc s e).1 (.inr e) (gnbEnvStep cfg tc s e).2.2 := by
  cases e
  · simp only [gnbEnvStep]; gok
  · simp only [gnbEnvStep]; gok
  · exact icsResultStep_ok cfg s _
  · exact requestReleaseStep_ok s _ _ _ _
  · exact releaseDoneStep_ok s _
  · exact modResultStep_ok cfg s _
  · exact rrcStateStep_ok s _ _
  · simp only [gnbEnvStep]; gok
  · exact ueReturnedStep_ok tc s
  · exact ueRadioCapStep_ok s _ _
  · exact suspendStep_ok s _
  · exact resumeStep_ok cfg s _ _ _
  · exact mtStep_ok s _ _ _
  · exact ranCpRelocStep_ok s _ _ _ _ _
  · exact retrieveUeInfoStep_ok s _

/-- What the expiry of the relocation timer does: nothing to identifiers. -/
def TickOk (s s' : GnbState) (os : List (NgMsg ⊕ GnbOut)) : Prop :=
  s'.amfId = s.amfId ∧ s'.ranId = s.ranId ∧ s'.oldAmfIds = s.oldAmfIds ∧
  s'.relCmd = s.relCmd ∧
  ∀ y, Sum.inl y ∈ os → y.amfUeId = s.amfId ∧ y.ranUeId = s.ranId ∧
    y.ep = .ueContextReleaseRequest ∧ y.kind = .initiating ∧
    y.amfUeId.isSome = true ∧ y.ranUeId.isSome = true

theorem relocExpiry_tick (cfg : GnbCfg) (s : GnbState) :
    TickOk s (relocExpiry cfg s).1 (relocExpiry cfg s).2.2 := by
  unfold relocExpiry TickOk
  repeat' split
  all_goals (try dsimp only)
  all_goals (try (repeat' split))
  all_goals simp_all [releaseRequest, mkMsg]

theorem expiries_tick (cfg : GnbCfg) :
    ∀ (ts : List Tm) (c : List Tm) (s : TState GnbState Tm),
      TickOk s.st ((gnbTimed cfg).handleExpiriesAux s c ts).1.st
        ((gnbTimed cfg).handleExpiriesAux s c ts).2 := by
  intro ts
  induction ts with
  | nil =>
    intro c s
    simp [TimedMachine.handleExpiriesAux, TickOk]
  | cons t ts ih =>
    intro c s
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih c s
    · have h1 : TickOk s.st (gnbTimed cfg |>.handleEvent s (.expiry t)).1.st
          (gnbTimed cfg |>.handleEvent s (.expiry t)).2 := by
        cases t
        simpa [TimedMachine.handleEvent, TimedMachine.react, gnbTimed] using relocExpiry_tick cfg s.st
      have h2 := ih (c ++ (((gnbTimed cfg).react s (.expiry t)).2.1.map TimerCmd.timer))
        ((gnbTimed cfg).handleEvent s (.expiry t)).1
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := h2
      refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, ?_⟩
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact a5 y hy
      · obtain ⟨c1, c2, c3, c4⟩ := b5 y hy
        exact ⟨c1.trans a1, c2.trans a2, c3, c4⟩

theorem gnb_step_ok (cfg : GnbCfg) (ord : ExpiryOrder Tm) (s : TState GnbState Tm)
    (i : NgMsg ⊕ GnbEnv) :
    GOk s.st ((gnb cfg ord).step s i).1.st i ((gnb cfg ord).step s i).2 := by
  cases i with
  | inl m =>
    simpa [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
      TimedMachine.react, gnbTimed] using gnbRecv_ok cfg s.st m
  | inr e =>
    cases e
    case tick =>
      have h := expiries_tick cfg ((s.timers.tick ord s.now).2) []
        { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
      obtain ⟨a1, a2, a3, a4, a5⟩ := h
      simp only [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleExpiries]
      refine ⟨Or.inl a1, Or.inl a2, fun x hx => Or.inl (by rw [a3] at hx; exact hx), ?_, ?_⟩
      · intro y hy; exact Or.inl (Or.inl (a5 y hy).1)
      · intro y hy; exact Or.inl (Or.inl (a5 y hy).2.1)
    all_goals
      first
        | (simpa [gnb, Machine.comap, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
            TimedMachine.react, gnbTimed] using gnbEnv_ok cfg ⟨s.timers, s.now⟩ s.st _)

/-! ## The AMF -/

def AmfSrcA (s : AmfState) (i : NgMsg ⊕ AmfEnv) (o : Option Nat) : Prop :=
  o = s.amfId ∨ o = none ∨ (∃ n, s.modPending = some (some n) ∧ o = some n) ∨
  (match i with
   | .inl m => o = m.amfUeId
   | .inr (.attach a _) => o = some a
   | .inr (.sendIcs f _ _ _ _) => o = some f
   | .inr (.establishConn f _) => o = some f
   | .inr (.authDecision _ f _) => o = some f
   | .inr _ => False)

def RanSrcA (s : AmfState) (i : NgMsg ⊕ AmfEnv) (o : Option Nat) : Prop :=
  o = s.ranId ∨ o = none ∨ o = s.ranCpIn ∨
  (match i with
   | .inl m => o = m.ranUeId
   | .inr (.attach _ r) => o = some r
   | .inr _ => False)

def AOk (s s' : AmfState) (i : NgMsg ⊕ AmfEnv) (os : List (NgMsg ⊕ AmfOut)) : Prop :=
  AmfSrcA s i s'.amfId ∧ RanSrcA s i s'.ranId ∧
  (s'.ranCpIn = s.ranCpIn ∨ s'.ranCpIn = none ∨
    (match i with | .inl m => s'.ranCpIn = m.ranUeId | .inr _ => False)) ∧
  (s'.modPending = s.modPending ∨ s'.modPending = none ∨
    (match i with | .inr (.sendMod ies) => s'.modPending = some (newAmfIdOf ies) | _ => False)) ∧
  (∀ y, Sum.inl y ∈ os → AmfSrcA s i y.amfUeId ∨ y.amfUeId = s'.amfId) ∧
  (∀ y, Sum.inl y ∈ os → RanSrcA s i y.ranUeId ∨ y.ranUeId = s'.ranId) ∧
  (∀ y, Sum.inl y ∈ os → y.ep = .ueContextModification → y.kind = .initiating →
    ∃ ies, i = .inr (.sendMod ies) ∧ y.ies = ies)

theorem some_getD (o : Option Nat) (h : ¬ o = none) : some (o.getD 0) = o := by
  cases o <;> simp_all

theorem getD_src (o : Option Nat) (f : Nat) (P : Prop) :
    some (o.getD f) = o ∨ P ∨ o.getD f = f := by
  cases o <;> simp

macro "aok" : tactic =>
  `(tactic| (
    repeat' split
    all_goals (try dsimp only)
    all_goals (try (repeat' split))
    all_goals simp_all [AOk, AmfSrcA, RanSrcA, mkMsg, amfMsg, releaseCommand, suspendFailure,
      resumeFailure, mtFailure, suspendResponse, resumeResponse, mtResponse, ueInfoTransfer,
      AmfState.up, AmfState.allocate, AmfState.idsMatch, aEffOuts, some_getD, getD_src]))

theorem recvIcsResp_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvIcsResp s m).1 (.inl m) (recvIcsResp s m).2 := by
  unfold recvIcsResp; aok
theorem recvRelReq_ok (cfg : Params) (s : AmfState) (m : NgMsg) :
    AOk s (recvRelReq cfg s m).1 (.inl m) (recvRelReq cfg s m).2 := by
  unfold recvRelReq; aok
theorem recvRelComplete_ok (cfg : Params) (s : AmfState) (m : NgMsg) :
    AOk s (recvRelComplete cfg s m).1 (.inl m) (recvRelComplete cfg s m).2 := by
  unfold recvRelComplete; aok
theorem recvModResp_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvModResp s m).1 (.inl m) (recvModResp s m).2 := by
  unfold recvModResp
  split
  · rename_i newId hm
    split
    · cases newId <;> simp_all [AOk, AmfSrcA, RanSrcA]
    · aok
  · aok
theorem recvRrcReport_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvRrcReport s m).1 (.inl m) (recvRrcReport s m).2 := by
  unfold recvRrcReport; aok
theorem recvRanCpReloc_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvRanCpReloc s m).1 (.inl m) (recvRanCpReloc s m).2 := by
  unfold recvRanCpReloc; aok
theorem recvRetrieve_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvRetrieve s m).1 (.inl m) (recvRetrieve s m).2 := by
  unfold recvRetrieve; aok
theorem recvSuspendReq_ok (cfg : Params) (s : AmfState) (m : NgMsg) :
    AOk s (recvSuspendReq cfg s m).1 (.inl m) (recvSuspendReq cfg s m).2 := by
  unfold recvSuspendReq; aok
theorem recvResumeReq_ok (cfg : Params) (s : AmfState) (m : NgMsg) :
    AOk s (recvResumeReq cfg s m).1 (.inl m) (recvResumeReq cfg s m).2 := by
  unfold recvResumeReq; aok
theorem recvMtReq_ok (s : AmfState) (m : NgMsg) :
    AOk s (recvMtReq s m).1 (.inl m) (recvMtReq s m).2 := by
  unfold recvMtReq; aok

theorem amfRecv_ok (cfg : Params) (s : AmfState) (m : NgMsg) :
    AOk s (amfRecv cfg s m).1 (.inl m) (amfRecv cfg s m).2 := by
  unfold amfRecv
  split
  · exact recvIcsResp_ok s m
  · exact recvIcsResp_ok s m
  · exact recvRelReq_ok cfg s m
  · exact recvRelComplete_ok cfg s m
  · exact recvModResp_ok s m
  · exact recvModResp_ok s m
  · exact recvRrcReport_ok s m
  · exact recvRanCpReloc_ok s m
  · exact recvRetrieve_ok s m
  · exact recvSuspendReq_ok cfg s m
  · exact recvResumeReq_ok cfg s m
  · exact recvMtReq_ok s m
  · aok
  · aok

theorem sendIcsStep_ok (s : AmfState) (f : Nat) (ies : List NgIE) (r g : Bool) (tv : TraceView) :
    AOk s (sendIcsStep s f ies r g tv).1 (.inr (.sendIcs f ies r g tv)) (sendIcsStep s f ies r g tv).2 := by
  unfold sendIcsStep; aok
theorem sendReleaseStep_ok (s : AmfState) (c : Cause) :
    AOk s (sendReleaseStep s c).1 (.inr (.sendRelease c)) (sendReleaseStep s c).2 := by
  unfold sendReleaseStep; aok
theorem sendModStep_ok (s : AmfState) (ies : List NgIE) :
    AOk s (sendModStep s ies).1 (.inr (.sendMod ies)) (sendModStep s ies).2 := by
  unfold sendModStep; aok
theorem establishStep_ok (s : AmfState) (f : Nat) (ies : List NgIE) :
    AOk s (establishStep s f ies).1 (.inr (.establishConn f ies)) (establishStep s f ies).2 := by
  unfold establishStep; aok
theorem sendAmfCpRelocStep_ok (s : AmfState) (ies : List NgIE) :
    AOk s (sendAmfCpRelocStep s ies).1 (.inr (.sendAmfCpReloc ies)) (sendAmfCpRelocStep s ies).2 := by
  unfold sendAmfCpRelocStep; aok
theorem suspendDecisionStep_ok (s : AmfState) (ok : Bool) (sec : Option Val) (c : Cause) :
    AOk s (suspendDecisionStep s ok sec c).1 (.inr (.suspendDecision ok sec c))
      (suspendDecisionStep s ok sec c).2 := by
  unfold suspendDecisionStep; aok
theorem resumeDecisionStep_ok (s : AmfState) (d : ResumeDecision) :
    AOk s (resumeDecisionStep s d).1 (.inr (.resumeDecision d)) (resumeDecisionStep s d).2 := by
  unfold resumeDecisionStep; aok
theorem mtDecisionStep_ok (s : AmfState) (ok : Bool) (c : Cause) :
    AOk s (mtDecisionStep s ok c).1 (.inr (.mtDecision ok c)) (mtDecisionStep s ok c).2 := by
  unfold mtDecisionStep; aok
theorem authDecisionStep_ok (s : AmfState) (ok : Bool) (f : Nat) (dl : Val) :
    AOk s (authDecisionStep s ok f dl).1 (.inr (.authDecision ok f dl)) (authDecisionStep s ok f dl).2 := by
  unfold authDecisionStep; aok
theorem ranPageStep_ok (s : AmfState) (ies : List NgIE) :
    AOk s (ranPageStep s ies).1 (.inr (.ranPage ies)) (ranPageStep s ies).2 := by
  unfold ranPageStep; aok

theorem amfEnv_ok (s : AmfState) (e : AmfEnv) :
    AOk s (amfEnvStep s e).1 (.inr e) (amfEnvStep s e).2 := by
  cases e
  · simp only [amfEnvStep]; aok
  · exact sendIcsStep_ok s _ _ _ _ _
  · exact sendReleaseStep_ok s _
  · exact sendModStep_ok s _
  · exact establishStep_ok s _ _
  · exact sendAmfCpRelocStep_ok s _
  · simp only [amfEnvStep]; aok
  · exact suspendDecisionStep_ok s _ _ _
  · exact resumeDecisionStep_ok s _
  · exact mtDecisionStep_ok s _ _
  · exact authDecisionStep_ok s _ _ _
  · exact ranPageStep_ok s _
  · simp only [amfEnvStep]; aok
  · simp only [amfEnvStep]; aok

theorem amf_step_ok (cfg : Params) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    AOk s ((amf cfg).step s i).1 i ((amf cfg).step s i).2 := by
  cases i with
  | inl m => exact amfRecv_ok cfg s m
  | inr e => exact amfEnv_ok s e

end FiveGLean.TS38413.Composition.UeCtx
