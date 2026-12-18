/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.UeContextStep

/-!
# UE NGAP IDs of the connected NG-RAN node and AMF (clause 8.3): agreement under a coherent environment

Everything here is about `Machine.connect kind (gnb cfg ord) (amf cfgA)`.

The environment of each node sets the identifiers (`attach`, the `fresh` identifier of an AMF
allocation, the RAN UE NGAP ID of a RAN CP relocation). A pair of nodes whose environments name
different pairs does not agree (see the `#guard`s of `Composition/UeContext.lean`), so the
agreement invariant is relative to a pair `(A, R)`: if the environment inputs of a schedule are
*coherent* (`Coh A R`), the only AMF UE NGAP ID present anywhere (states, channels, logs) is `A`
and the only RAN UE NGAP ID is `R`.
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

/-- The state of the connected nodes. -/
abbrev UNet := Net (TState GnbState Tm) AmfState NgMsg NgMsg

/-- Scheduling inputs. -/
abbrev UIn := NetInput GnbEnv AmfEnv

/-- The connected NG-RAN node and AMF. -/
def ueLink (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) :=
  Machine.connect kind (gnb cg ord) (amf ca)

/-- `o` is absent or equal to `x`. -/
def OptEq (x : Nat) (o : Option Nat) : Prop := ∀ y, o = some y → y = x

theorem optEq_none (x : Nat) : OptEq x none := by intro y h; cases h
theorem optEq_some (x : Nat) : OptEq x (some x) := by intro y h; cases h; rfl

/-- Coherence of one scheduling input with the pair `(A, R)`. -/
def Coh (A R : Nat) : UIn → Prop
  | .envA (.attach a r) => a = A ∧ r = R
  | .envA (.ranCpReloc ran _ _ _ _) => ran = R
  | .envB (.attach a r) => a = A ∧ r = R
  | .envB (.sendIcs f _ _ _ _) => f = A
  | .envB (.establishConn f _) => f = A
  | .envB (.authDecision _ f _) => f = A
  | .envB (.sendMod ies) =>
      ∀ n : Int, (ies.find? (·.id == idNewAMFUENGAPID)).map NgIE.val = some (.int n) →
        n < 0 ∨ n = A
  | _ => True

/-- Identifiers of a message. -/
def IdOk (A R : Nat) (x : NgMsg) : Prop := OptEq A x.amfUeId ∧ OptEq R x.ranUeId

/-- The New AMF UE NGAP ID IE of a UE CONTEXT MODIFICATION REQUEST is the identifier `A` (or
unusable). -/
def NewOk (A : Nat) (x : NgMsg) : Prop :=
  x.ep = .ueContextModification → x.kind = .initiating →
    ∀ n : Int, x.find? idNewAMFUENGAPID = some (.int n) → n < 0 ∨ n = A

def GAg (A R : Nat) (s : GnbState) : Prop :=
  OptEq A s.amfId ∧ OptEq R s.ranId ∧ ∀ x ∈ s.oldAmfIds, x = A

def AAg (A R : Nat) (s : AmfState) : Prop :=
  OptEq A s.amfId ∧ OptEq R s.ranId ∧ OptEq R s.ranCpIn ∧ ∀ k, s.modPending = some (some k) → k = A

/-- The agreement invariant. -/
structure Agree (A R : Nat) (n : UNet) : Prop where
  g : GAg A R n.a.st
  a : AAg A R n.b
  ab : ∀ x ∈ n.ab, IdOk A R x
  recvAB : ∀ x ∈ n.recvAB, IdOk A R x
  sentAB : ∀ x ∈ n.sentAB, IdOk A R x
  ba : ∀ x ∈ n.ba, IdOk A R x ∧ NewOk A x
  recvBA : ∀ x ∈ n.recvBA, IdOk A R x ∧ NewOk A x
  sentBA : ∀ x ∈ n.sentBA, IdOk A R x ∧ NewOk A x

theorem Agree.init (A R : Nat) (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) :
    Agree A R (ueLink kind cg ord ca).init :=
  { g := ⟨optEq_none _, optEq_none _, by simp [ueLink, Machine.connect, gnb, Machine.comap,
        TimedMachine.toMachine, gnbTimed]⟩,
    a := ⟨optEq_none _, optEq_none _, optEq_none _, by simp [ueLink, Machine.connect, amf]⟩,
    ab := by simp [ueLink, Machine.connect], recvAB := by simp [ueLink, Machine.connect],
    sentAB := by simp [ueLink, Machine.connect], ba := by simp [ueLink, Machine.connect],
    recvBA := by simp [ueLink, Machine.connect], sentBA := by simp [ueLink, Machine.connect] }

theorem mem_peerMsgs {α β : Type} {os : List (α ⊕ β)} {y : α} :
    y ∈ peerMsgs os ↔ Sum.inl y ∈ os := by
  simp only [peerMsgs, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | inl x => cases h; exact ho
    | inr _ => cases h
  · intro h; exact ⟨_, h, rfl⟩

def IAg (A R : Nat) : NgMsg ⊕ GnbEnv → Prop
  | .inl m => IdOk A R m ∧ NewOk A m
  | .inr (.attach a r) => a = A ∧ r = R
  | .inr (.ranCpReloc ran _ _ _ _) => ran = R
  | .inr _ => True

theorem newAmfOf_eq {A : Nat} {m : NgMsg} (h : NewOk A m) (hm : m.ep = .ueContextModification)
    (hk : m.kind = .initiating) : OptEq A (newAmfOf m) := by
  intro k hk'
  unfold newAmfOf at hk'
  split at hk'
  · rename_i n hn
    split at hk'
    · rename_i hn0
      cases hk'
      rcases h hm hk n hn with h1 | h1
      · omega
      · omega
    · cases hk'
  · cases hk'

theorem gok_agree {A R : Nat} {s s' : GnbState} {i : NgMsg ⊕ GnbEnv} {os : List (NgMsg ⊕ GnbOut)}
    (h : GOk s s' i os) (hs : GAg A R s) (hi : IAg A R i) :
    GAg A R s' ∧ ∀ y, Sum.inl y ∈ os → IdOk A R y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨s1, s2, s3⟩ := hs
  have ha : ∀ o, AmfSrcG s i o → OptEq A o := by
    intro o ho
    unfold AmfSrcG at ho
    rcases ho with ho | ho | ⟨x, hx, ho⟩ | ho
    · subst ho; exact s1
    · subst ho; exact optEq_none _
    · subst ho; intro y hy; cases hy; exact s3 _ hx
    · cases i with
      | inl m =>
        simp only at ho
        rcases ho with ho | ⟨hm, hk, ho⟩
        · subst ho; exact hi.1.1
        · subst ho; exact newAmfOf_eq hi.2 hm hk
      | inr e =>
        cases e <;> simp only at ho <;> first | exact ho.elim | skip
        case attach a r => subst ho; intro y hy; cases hy; exact hi.1
  have hr : ∀ o, RanSrcG s i o → OptEq R o := by
    intro o ho
    unfold RanSrcG at ho
    rcases ho with ho | ho | ho
    · subst ho; exact s2
    · subst ho; exact optEq_none _
    · cases i with
      | inl m => simp only at ho; subst ho; exact hi.1.2
      | inr e =>
        cases e <;> simp only at ho <;> first | exact ho.elim | skip
        case attach a r => subst ho; intro y hy; cases hy; exact hi.2
        case ranCpReloc ran a b c d => subst ho; intro y hy; cases hy; exact hi
  refine ⟨⟨ha _ h1, hr _ h2, ?_⟩, ?_⟩
  · intro x hx
    rcases h3 x hx with h | h
    · exact s3 x h
    · exact s1 x h
  · intro y hy
    refine ⟨?_, ?_⟩
    · rcases h4 y hy with h | h
      · exact ha _ h
      · rw [h]; exact ha _ h1
    · rcases h5 y hy with h | h
      · exact hr _ h
      · rw [h]; exact hr _ h2

def IAA (A R : Nat) : NgMsg ⊕ AmfEnv → Prop
  | .inl m => IdOk A R m
  | .inr (.attach a r) => a = A ∧ r = R
  | .inr (.sendIcs f _ _ _ _) => f = A
  | .inr (.establishConn f _) => f = A
  | .inr (.authDecision _ f _) => f = A
  | .inr (.sendMod ies) =>
      ∀ n : Int, (ies.find? (·.id == idNewAMFUENGAPID)).map NgIE.val = some (.int n) →
        n < 0 ∨ n = A
  | .inr _ => True

theorem newAmfIdOf_eq {A : Nat} {ies : List NgIE}
    (h : ∀ n : Int, (ies.find? (·.id == idNewAMFUENGAPID)).map NgIE.val = some (.int n) →
      n < 0 ∨ n = A) : OptEq A (newAmfIdOf ies) := by
  intro k hk
  unfold newAmfIdOf at hk
  cases hf : ies.find? (·.id == idNewAMFUENGAPID) with
  | none => simp [hf] at hk
  | some ie =>
    rw [hf] at hk
    simp only [Option.bind_some] at hk
    split at hk
    · rename_i n hn
      split at hk
      · rename_i h0
        cases hk
        have := h n (by simp [hf, hn])
        omega
      · cases hk
    · cases hk

theorem aok_agree {A R : Nat} {s s' : AmfState} {i : NgMsg ⊕ AmfEnv} {os : List (NgMsg ⊕ AmfOut)}
    (h : AOk s s' i os) (hs : AAg A R s) (hi : IAA A R i) :
    AAg A R s' ∧ ∀ y, Sum.inl y ∈ os → IdOk A R y ∧ NewOk A y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have ha : ∀ o, AmfSrcA s i o → OptEq A o := by
    intro o ho
    unfold AmfSrcA at ho
    rcases ho with ho | ho | ⟨n, hn, ho⟩ | ho
    · subst ho; exact s1
    · subst ho; exact optEq_none _
    · subst ho; intro y hy; cases hy; exact s4 _ hn
    · cases i with
      | inl m => simp only at ho; subst ho; exact hi.1
      | inr e =>
        cases e <;> simp only at ho <;> first | exact ho.elim | skip
        case attach a r => subst ho; intro y hy; cases hy; exact hi.1
        case sendIcs f a b c d => subst ho; intro y hy; cases hy; exact hi
        case establishConn f a => subst ho; intro y hy; cases hy; exact hi
        case authDecision a f b => subst ho; intro y hy; cases hy; exact hi
  have hr : ∀ o, RanSrcA s i o → OptEq R o := by
    intro o ho
    unfold RanSrcA at ho
    rcases ho with ho | ho | ho | ho
    · subst ho; exact s2
    · subst ho; exact optEq_none _
    · subst ho; exact s3
    · cases i with
      | inl m => simp only at ho; subst ho; exact hi.2
      | inr e =>
        cases e <;> simp only at ho <;> first | exact ho.elim | skip
        case attach a r => subst ho; intro y hy; cases hy; exact hi.2
  refine ⟨⟨ha _ h1, hr _ h2, ?_, ?_⟩, ?_⟩
  · rcases h3 with h | h | h
    · rw [h]; exact s3
    · rw [h]; exact optEq_none _
    · cases i with
      | inl m => simp only at h; rw [h]; exact hi.2
      | inr e => simp only at h
  · intro k hk
    rcases h4 with h | h | h
    · rw [h] at hk; exact s4 k hk
    · rw [h] at hk; cases hk
    · cases i with
      | inl m => simp only at h
      | inr e =>
        cases e <;> simp only at h <;> first | exact h.elim | skip
        case sendMod ies =>
          rw [h] at hk
          exact newAmfIdOf_eq hi k (by simpa using hk)
  · intro y hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h5 y hy with h | h
      · exact ha _ h
      · rw [h]; exact ha _ h1
    · rcases h6 y hy with h | h
      · exact hr _ h
      · rw [h]; exact hr _ h2
    · intro hep hk n hn
      obtain ⟨ies, rfl, hies⟩ := h7 y hy hep hk
      apply hi n
      simpa [NgMsg.find?, hies] using hn

theorem agree_step (A R : Nat) (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (n : UNet) (i : UIn) (hn : Agree A R n) (hc : Coh A R i) :
    Agree A R ((ueLink kind cg ord ca).step n i).1 := by
  cases i with
  | envA e =>
    have hi : IAg A R (.inr e) := by cases e <;> first | exact hc | trivial
    obtain ⟨hg, hy⟩ := gok_agree (gnb_step_ok cg ord n.a (.inr e)) hn.g hi
    refine ⟨hg, hn.a, ?_, hn.recvAB, ?_, hn.ba, hn.recvBA, hn.sentBA⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn.ab x hx
      · exact hy x (mem_peerMsgs.mp hx)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn.sentAB x hx
      · exact hy x (mem_peerMsgs.mp hx)
  | envB e =>
    have hi : IAA A R (.inr e) := by cases e <;> first | exact hc | trivial
    obtain ⟨ha, hy⟩ := aok_agree (amf_step_ok ca n.b (.inr e)) hn.a hi
    refine ⟨hn.g, ha, hn.ab, hn.recvAB, hn.sentAB, ?_, hn.recvBA, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn.ba x hx
      · exact hy x (mem_peerMsgs.mp hx)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn.sentBA x hx
      · exact hy x (mem_peerMsgs.mp hx)
  | deliverAB =>
    simp only [ueLink, Machine.connect]
    cases hab : n.ab with
    | nil => simpa [hab] using hn
    | cons x rest =>
      simp only [hab]
      have hx : IdOk A R x := hn.ab x (by rw [hab]; simp)
      obtain ⟨ha, hy⟩ := aok_agree (amf_step_ok ca n.b (.inl x)) hn.a hx
      refine ⟨hn.g, ha, ?_, ?_, hn.sentAB, ?_, hn.recvBA, ?_⟩
      · intro z hz; exact hn.ab z (by rw [hab]; exact List.mem_cons_of_mem _ hz)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.recvAB z hz
        · simp at hz; rw [hz]; exact hx
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.ba z hz
        · exact hy z (mem_peerMsgs.mp hz)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.sentBA z hz
        · exact hy z (mem_peerMsgs.mp hz)
  | deliverBA =>
    simp only [ueLink, Machine.connect]
    cases hba : n.ba with
    | nil => simpa [hba] using hn
    | cons x rest =>
      simp only [hba]
      have hx : IdOk A R x ∧ NewOk A x := hn.ba x (by rw [hba]; simp)
      obtain ⟨hg, hy⟩ := gok_agree (gnb_step_ok cg ord n.a (.inl x)) hn.g hx
      refine ⟨hg, hn.a, ?_, hn.recvAB, ?_, ?_, ?_, hn.sentBA⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.ab z hz
        · exact hy z (mem_peerMsgs.mp hz)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.sentAB z hz
        · exact hy z (mem_peerMsgs.mp hz)
      · intro z hz; exact hn.ba z (by rw [hba]; exact List.mem_cons_of_mem _ hz)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hn.recvBA z hz
        · simp at hz; rw [hz]; exact hx
  | loseAB =>
    simp only [ueLink, Machine.connect]
    cases kind with
    | reliable => exact hn
    | lossy =>
      exact ⟨hn.g, hn.a, fun x hx => hn.ab x (List.mem_of_mem_drop hx), hn.recvAB, hn.sentAB,
        hn.ba, hn.recvBA, hn.sentBA⟩
  | loseBA =>
    simp only [ueLink, Machine.connect]
    cases kind with
    | reliable => exact hn
    | lossy =>
      exact ⟨hn.g, hn.a, hn.ab, hn.recvAB, hn.sentAB,
        fun x hx => hn.ba x (List.mem_of_mem_drop hx), hn.recvBA, hn.sentBA⟩

/-- Over every coherent schedule the agreement invariant holds. -/
theorem agree_run (A R : Nat) (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) :
    ∀ (is : List UIn) (n : UNet), Agree A R n → (∀ i ∈ is, Coh A R i) →
      Agree A R ((ueLink kind cg ord ca).run n is).1 := by
  intro is
  induction is with
  | nil => intro n hn _; exact hn
  | cons i is ih =>
    intro n hn hc
    exact ih _ (agree_step A R kind cg ord ca n i hn (hc i (by simp)))
      (fun j hj => hc j (List.mem_cons_of_mem _ hj))

end FiveGLean.TS38413.Composition.UeCtx
