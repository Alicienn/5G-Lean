/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelRelUe
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: invariants of the UE machine

Invariants of the `TimedMachine` of `ModRelRelUe.lean`, for every choice of the
implementation-dependent parameters (`Config`) and every order of simultaneous expiries:

* `StInv` (all events): at most four retransmissions of either request; the PTI of a
  procedure in progress is in use, and the two procedures never share a PTI;
* `TimStrong` (every input): T3581 runs exactly while a modification is in progress and T3582
  exactly while a release is in progress;
* `TimWeak` (every event, including the expiries and the ticks): a running T3581 (T3582) implies
  a modification (release) in progress, so a timer never runs after its procedure ended.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM

/-- Counter bounds and PTI discipline. -/
structure StInv (st : UeSt) : Prop where
  modBound : ∀ m, st.mod = some m → m.retx ≤ maxRetransmissions
  relBound : ∀ r, st.rel = some r → r.retx ≤ maxRetransmissions
  modPti : ∀ m, st.mod = some m → m.pti ∈ st.used
  relPti : ∀ r, st.rel = some r → r.pti ∈ st.used
  distinct : ∀ m r, st.mod = some m → st.rel = some r → m.pti ≠ r.pti

/-- Timer discipline: a timer runs exactly while its procedure is in progress. -/
structure TimStrong (st : UeSt) (ts : Timers UeTimer) : Prop where
  t3581 : st.mod.isSome = ts.isRunning .t3581
  t3582 : st.rel.isSome = ts.isRunning .t3582

/-- A running timer implies that its procedure is in progress. -/
structure TimWeak (st : UeSt) (ts : Timers UeTimer) : Prop where
  t3581 : ts.isRunning .t3581 = true → st.mod.isSome = true
  t3582 : ts.isRunning .t3582 = true → st.rel.isSome = true

theorem TimStrong.weak {st : UeSt} {ts : Timers UeTimer} (h : TimStrong st ts) : TimWeak st ts :=
  ⟨fun hr => by rw [h.t3581]; exact hr, fun hr => by rw [h.t3582]; exact hr⟩

theorem StInv.of_fields {st st' : UeSt} (h : StInv st) (hm : st'.mod = st.mod)
    (hr : st'.rel = st.rel) (hu : st'.used = st.used) : StInv st' where
  modBound m h' := h.modBound m (hm.symm.trans h')
  relBound r h' := h.relBound r (hr.symm.trans h')
  modPti m h' := hu ▸ h.modPti m (hm.symm.trans h')
  relPti r h' := hu ▸ h.relPti r (hr.symm.trans h')
  distinct m r h1 h2 := h.distinct m r (hm.symm.trans h1) (hr.symm.trans h2)

theorem TimStrong.of_fields {st st' : UeSt} {ts : Timers UeTimer} (h : TimStrong st ts)
    (hm : st'.mod = st.mod) (hr : st'.rel = st.rel) : TimStrong st' ts :=
  ⟨by rw [hm]; exact h.t3581, by rw [hr]; exact h.t3582⟩

/-- A handler that preserves the invariants of an input. -/
def PresStrong (f : UeSt → Step) : Prop :=
  ∀ st ts, StInv st → TimStrong st ts →
    StInv (f st).1 ∧ TimStrong (f st).1 (ts.applyAll (f st).2.1)

/-- A handler that preserves the invariants of an expiry. -/
def PresWeak (f : UeSt → Step) : Prop :=
  ∀ st ts, StInv st → TimWeak st ts →
    StInv (f st).1 ∧ TimWeak (f st).1 (ts.applyAll (f st).2.1)

section Helpers

theorem running_start (ts : Timers UeTimer) (t t' : UeTimer) (v : Nat) :
    (ts.start t v).isRunning t' = (if t' = t then true else ts.isRunning t') := by
  unfold Timers.isRunning Timers.start
  by_cases h : t' = t <;> simp [h]

theorem running_stop (ts : Timers UeTimer) (t t' : UeTimer) :
    (ts.stop t).isRunning t' = (if t' = t then false else ts.isRunning t') := by
  unfold Timers.isRunning Timers.stop
  by_cases h : t' = t <;> simp [h]

theorem mem_erase_of_ne_symm {a b : Nat} {l : List Nat} (h : b ≠ a) : a ∈ l.erase b ↔ a ∈ l :=
  List.mem_erase_of_ne (Ne.symm h)

attribute [local simp] mem_erase_of_ne_symm

end Helpers

set_option hygiene false in
/-- Leaf tactic of the case analyses. -/
macro "inv_leaf" : tactic =>
  `(tactic| (
    try (have hfresh := allocPti_fresh ‹allocPti _ = some _›)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp_all [Timers.applyAll, Timers.apply, running_start, running_stop, maxRetransmissions,
        abortMod, abortRel, freePti] <;>
      (try omega) <;>
      (try (intro r hr; exact (mem_erase_of_ne_symm (h7 r hr)).mpr (h6 r hr))) <;>
      (try (intro m' hm hc; have hh := h5 m' hm; rw [hc] at hh; exact hfresh hh)) <;>
      (try (intro r' hr hc; have hh := h6 r' hr; rw [← hc] at hh; exact hfresh hh))))

theorem modExpiry_pres (cfg : Config) : PresWeak (modExpiry cfg) := by
  intro st ts hs ht
  obtain ⟨h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨h1, h2⟩ := ht
  unfold modExpiry
  repeat' split
  all_goals inv_leaf

theorem relExpiry_pres (cfg : Config) : PresWeak (relExpiry cfg) := by
  intro st ts hs ht
  obtain ⟨h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨h1, h2⟩ := ht
  unfold relExpiry
  repeat' split
  all_goals inv_leaf

theorem startRel_pres (cfg : Config) (c : Option Nat) (m o : Bool) :
    PresStrong (fun st => startRel cfg st c m o) := by
  intro st ts hs ht
  obtain ⟨h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨h1, h2⟩ := ht
  dsimp only
  unfold startRel
  repeat' split
  all_goals inv_leaf


set_option hygiene false in
/-- Open the invariants, unfold a handler and split all its cases. -/
macro "pres_proof" f:ident : tactic =>
  `(tactic| (
    intro st ts hs ht
    obtain ⟨h3, h4, h5, h6, h7⟩ := hs
    obtain ⟨h1, h2⟩ := ht
    dsimp only
    unfold $f
    try (by_cases hrp : cfg.releasePtiOnAbort = true)
    all_goals (repeat' split)
    all_goals inv_leaf))

theorem startMod_pres (cfg : Config) (f : ModFacts) (o : Bool) :
    PresStrong (fun st => startMod cfg st f o) := by
  intro st ts hs ht
  obtain ⟨h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨h1, h2⟩ := ht
  dsimp only
  unfold startMod
  split
  · inv_leaf
  · generalize hd : initDecision (modInitFacts cfg st f).init = d
    cases d
    all_goals first | (dsimp only; inv_leaf; done) | (dsimp only; split <;> inv_leaf)

theorem rxModReject_pres (cfg : Config) (p : Pti) (r : Reject) :
    PresStrong (fun st => rxModReject cfg st p r) := by pres_proof rxModReject

theorem modNotFwd_pres (cfg : Config) (w : NotFwd) :
    PresStrong (fun st => modNotFwd cfg st w) := by pres_proof modNotFwd

theorem modN1Release_pres (cfg : Config) : PresStrong (fun st => modN1Release cfg st) := by
  pres_proof modN1Release

theorem modRelCommand_pres (cfg : Config) (psi : Nat) :
    PresStrong (fun st => modRelCommand cfg st psi) := by pres_proof modRelCommand

theorem rxRelReject_pres (cfg : Config) (p : Pti) : PresStrong (fun st => rxRelReject cfg st p) := by
  pres_proof rxRelReject

theorem modCommandDuringRel_pres (psi : Nat) : PresStrong (fun st => modCommandDuringRel st psi) := by
  pres_proof modCommandDuringRel

theorem relCommand_pres (cfg : Config) (psi : Nat) (p : Pti) (a : Option Access) :
    PresStrong (fun st => relCommand cfg st psi p a) := by
  intro st ts hs ht
  have hm := modRelCommand_pres cfg psi st ts hs ht
  obtain ⟨h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨h1, h2⟩ := ht
  dsimp only
  unfold relCommand
  repeat' split
  all_goals first | exact hm | inv_leaf

theorem relNotFwd_pres (cfg : Config) (w : NotFwd) :
    PresStrong (fun st => relNotFwd cfg st w) := by pres_proof relNotFwd

theorem relN1Release_pres (cfg : Config) : PresStrong (fun st => relN1Release cfg st) := by
  pres_proof relN1Release


theorem startDeferred_pres (cfg : Config) : PresStrong (fun st => startDeferred cfg st) := by
  intro st ts hs ht
  dsimp only
  unfold startDeferred
  split
  · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩
  · exact startMod_pres cfg _ _ _ ts (hs.of_fields rfl rfl rfl) (ht.of_fields rfl rfl)

theorem resumeDelayedRel_pres (cfg : Config) :
    PresStrong (fun st => resumeDelayedRel cfg st) := by
  intro st ts hs ht
  dsimp only
  unfold resumeDelayedRel
  split
  · exact startRel_pres cfg _ _ _ _ ts (hs.of_fields rfl rfl rfl) (ht.of_fields rfl rfl)
  · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩

theorem afterS1ToN1_pres (cfg : Config) (f : ModFacts) :
    PresStrong (fun st => afterS1ToN1 cfg st f) := by
  intro st ts hs ht
  dsimp only
  unfold afterS1ToN1
  split
  · exact startMod_pres cfg _ _ _ ts hs ht
  · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩

theorem chain_pres (cfg : Config) {f : UeSt → Step} (hf : PresStrong f) :
    PresStrong (fun st => chain cfg (f st)) := by
  intro st ts hs ht
  have h1 := hf st ts hs ht
  dsimp only
  unfold chain
  split
  · have h2 := startRel_pres cfg none false false (f st).1 (ts.applyAll (f st).2.1) h1.1 h1.2
    refine ⟨h2.1, ?_⟩
    simpa [Timers.applyAll, List.foldl_append] using h2.2
  · exact h1

theorem boEvent_pres (cfg : Config) (e : BoEvent) : PresStrong (fun st => boEvent cfg st e) := by
  intro st ts hs ht
  dsimp only
  unfold boEvent
  dsimp only
  split
  · split
    · exact startMod_pres cfg _ _ _ ts (hs.of_fields rfl rfl rfl) (ht.of_fields rfl rfl)
    · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩
  · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩

theorem n1Release_pres (cfg : Config) :
    PresStrong (fun st => let a := modN1Release cfg st
                          let b := relN1Release cfg a.1
                          (b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)) := by
  intro st ts hs ht
  have h1 := modN1Release_pres cfg st ts hs ht
  have h2 := relN1Release_pres cfg _ _ h1.1 h1.2
  refine ⟨h2.1, ?_⟩
  simpa [Timers.applyAll, List.foldl_append] using h2.2

/-- Every input handled in a state that satisfies the invariants leads to a state that satisfies
them. -/
theorem input_pres (cfg : Config) (ctx : TCtx UeTimer) (i : Input) :
    PresStrong (fun st => handle cfg ctx st (.input i)) := by
  cases i with
  | startMod f o => exact chain_pres cfg (startMod_pres cfg f o)
  | startDeferred => exact chain_pres cfg (startDeferred_pres cfg)
  | startRel c m o => exact startRel_pres cfg c m o
  | rxModReject p r => exact chain_pres cfg (rxModReject_pres cfg p r)
  | rxRelReject p => exact rxRelReject_pres cfg p
  | rxRelCommand psi p a => exact relCommand_pres cfg psi p a
  | serviceAreaAllowed => exact resumeDelayedRel_pres cfg
  | interSystemChangeToN1 f => exact chain_pres cfg (afterS1ToN1_pres cfg f)
  | rxModCommand psi => exact modCommandDuringRel_pres psi
  | notFwdMod psi w =>
    intro st ts hs ht
    unfold handle
    dsimp only
    split
    · exact modNotFwd_pres cfg w st ts hs ht
    · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩
  | notFwdRel psi w =>
    intro st ts hs ht
    unfold handle
    dsimp only
    split
    · exact relNotFwd_pres cfg w st ts hs ht
    · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩
  | notFwdCongestion psi r =>
    intro st ts hs ht
    unfold handle
    dsimp only
    split
    · exact modNotFwd_pres cfg _ _ ts (hs.of_fields rfl rfl rfl) (ht.of_fields rfl rfl)
    · exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩
  | n1Release => exact n1Release_pres cfg
  | boEvent e => exact chain_pres cfg (boEvent_pres cfg e)
  | dlRqi =>
    intro st ts hs ht
    exact ⟨hs.of_fields rfl rfl rfl, ht.of_fields rfl rfl⟩

/-- Every expiry leaves the invariants true. -/
theorem expiry_pres (cfg : Config) (ctx : TCtx UeTimer) (t : UeTimer) :
    PresWeak (fun st => handle cfg ctx st (.expiry t)) := by
  cases t <;> first
    | exact modExpiry_pres cfg
    | exact relExpiry_pres cfg
    | exact fun st ts hs ht => ⟨hs, ht⟩


/-- Timers that agree with the procedures in progress. -/
def timersOf (st : UeSt) : Timers UeTimer :=
  ⟨fun t => match t with
    | .t3581 => if st.mod.isSome then some 1 else none
    | .t3582 => if st.rel.isSome then some 1 else none
    | _ => none⟩

theorem timersOf_strong (st : UeSt) : TimStrong st (timersOf st) := by
  constructor <;> unfold Timers.isRunning timersOf <;> simp <;> split <;> simp_all

/-- Every event preserves the counter bounds and the PTI discipline. -/
theorem handle_stInv (cfg : Config) (ctx : TCtx UeTimer) (st : UeSt) (e : TEvent Input UeTimer)
    (h : StInv st) : StInv (handle cfg ctx st e).1 := by
  cases e with
  | input i => exact (input_pres cfg ctx i st (timersOf st) h (timersOf_strong st)).1
  | expiry t => exact (expiry_pres cfg ctx t st (timersOf st) h (timersOf_strong st).weak).1

theorem init_stInv (cfg : Config) (info : SessInfo) : StInv ((machine cfg info).init) where
  modBound := by simp [machine]
  relBound := by simp [machine]
  modPti := by simp [machine]
  relPti := by simp [machine]
  distinct := by simp [machine]

/-- `StInv` is an inductive invariant of the UE machine: every input and every tick preserves
it, for every configuration and every order of simultaneous expiries. -/
theorem machine_stInv (cfg : Config) (info : SessInfo) (ord : ExpiryOrder UeTimer)
    (s : TState UeSt UeTimer) (i : TInput Input) (h : StInv s.st) :
    StInv (((machine cfg info).toMachine ord).step s i).1.st := by
  cases i with
  | input i => exact handle_stInv cfg ⟨s.timers, s.now⟩ s.st (.input i) h
  | tick =>
    unfold TimedMachine.toMachine
    dsimp only
    exact TimedMachine.handleExpiries_preserve (m := machine cfg info) (P := fun s' => StInv s'.st)
      (fun s' t hs' => handle_stInv cfg ⟨s'.timers, s'.now⟩ s'.st (.expiry t) hs') _ _ h

/-- Timer discipline of the inputs: T3581 runs exactly while a modification is in progress and
T3582 exactly while a release is in progress, before and after every input. -/
theorem machine_input_timers (cfg : Config) (info : SessInfo) (ord : ExpiryOrder UeTimer)
    (s : TState UeSt UeTimer) (i : Input) (h : StInv s.st) (ht : TimStrong s.st s.timers) :
    TimStrong (((machine cfg info).toMachine ord).step s (.input i)).1.st
      (((machine cfg info).toMachine ord).step s (.input i)).1.timers := by
  have := (input_pres cfg ⟨s.timers, s.now⟩ i s.st s.timers h ht).2
  exact this

/-- A tick keeps the weak timer discipline: a running T3581 or T3582 implies that its procedure
is in progress. -/
theorem tick_weak (st : UeSt) (ts : Timers UeTimer) (ord : ExpiryOrder UeTimer) (now : Nat)
    (h : TimWeak st ts) : TimWeak st (ts.tick ord now).1 := by
  constructor
  · intro hr
    apply h.t3581
    unfold Timers.isRunning at hr ⊢
    rw [Timers.tick_remaining] at hr
    cases hh : ts.remaining .t3581 with
    | none => simp [hh, Timers.decr] at hr
    | some r => rfl
  · intro hr
    apply h.t3582
    unfold Timers.isRunning at hr ⊢
    rw [Timers.tick_remaining] at hr
    cases hh : ts.remaining .t3582 with
    | none => simp [hh, Timers.decr] at hr
    | some r => rfl

end FiveGLean.TS24501.SM.ModRel
