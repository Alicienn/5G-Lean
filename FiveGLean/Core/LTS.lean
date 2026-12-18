/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Labelled transition systems and computable machines

This module is the behavioural backbone of the library. Every protocol
procedure (5GMM, 5GSM, RRC, NGAP, PDCP, ...) is written as a `Machine`: a
computable Mealy machine `step : State → Input → State × List Output`. A machine
can be executed (N4: simulation, replay of real traces) and has a relational
view `Machine.toLTS` on which properties are proved (N3).

Two levels:

* `LTS σ α`: a relational labelled transition system with initial states
  `Init` and a step relation `Step s a s'`. It may be nondeterministic. It is
  the level of specifications, abstract models and proofs: executions `Exec`,
  reachability, traces, inductive invariants, forward simulations and trace
  inclusion.
* `Machine σ ι ο`: a deterministic, computable Mealy machine. Its relational
  view `toLTS` has labels `ι × List ο` (the input and the outputs it caused),
  and `Machine.exec_iff_trace` proves that the relational executions are
  exactly the computed ones.

Implementation-dependent behaviour is never fixed arbitrarily. It is either a
static parameter of the function that builds the machine (a policy, a timer
value), or a dynamic choice carried by the input (an oracle, see
`Machine.ofOracle`). A property proved for the machine then holds for every
policy and every sequence of choices.

See `docs/LTS.md` for the design and a guide to writing protocol models.
-/

namespace FiveGLean.Core

/-! ## Relational labelled transition systems -/

/-- A labelled transition system over states `σ` and labels `α`. -/
structure LTS (σ α : Type) where
  /-- Initial states. -/
  Init : σ → Prop
  /-- `Step s a s'`: from `s`, the system can take a transition labelled `a`
  and reach `s'`. -/
  Step : σ → α → σ → Prop

namespace LTS

variable {σ α : Type} (L : LTS σ α)

/-- `Exec s l s'`: from `s`, the system can perform the sequence of labels `l`
and reach `s'`. -/
inductive Exec : σ → List α → σ → Prop
  | nil (s : σ) : Exec s [] s
  | cons {s : σ} {a : α} {s₁ : σ} {l : List α} {s₂ : σ} :
      L.Step s a s₁ → Exec s₁ l s₂ → Exec s (a :: l) s₂

/-- A state reachable from an initial state. -/
def Reachable (s : σ) : Prop :=
  ∃ s₀ l, L.Init s₀ ∧ L.Exec s₀ l s

/-- The finite traces of the system: label sequences performed from an initial
state. -/
def Traces (l : List α) : Prop :=
  ∃ s₀ s, L.Init s₀ ∧ L.Exec s₀ l s

/-- `P` is preserved by every transition (the step case of an inductive
invariant). -/
def Stable (P : σ → Prop) : Prop :=
  ∀ s a s', P s → L.Step s a s' → P s'

/-- `P` is an inductive invariant: it holds initially and is stable. -/
structure Inductive (P : σ → Prop) : Prop where
  init : ∀ s, L.Init s → P s
  step : L.Stable P

variable {L}

theorem Exec.single {s : σ} {a : α} {s' : σ} (h : L.Step s a s') : L.Exec s [a] s' :=
  .cons h (.nil _)

theorem Exec.append {s₁ s₂ s₃ : σ} {l₁ l₂ : List α}
    (h₁ : L.Exec s₁ l₁ s₂) (h₂ : L.Exec s₂ l₂ s₃) : L.Exec s₁ (l₁ ++ l₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem Exec.split {s₁ s₃ : σ} {l₁ l₂ : List α} (h : L.Exec s₁ (l₁ ++ l₂) s₃) :
    ∃ s₂, L.Exec s₁ l₁ s₂ ∧ L.Exec s₂ l₂ s₃ := by
  induction l₁ generalizing s₁ with
  | nil => exact ⟨s₁, .nil _, h⟩
  | cons a l ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨s₂, h₁, h₂⟩ := ih hr
      exact ⟨s₂, .cons hs h₁, h₂⟩

theorem exec_nil_iff {s s' : σ} : L.Exec s [] s' ↔ s = s' := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

theorem exec_cons_iff {s s' : σ} {a : α} {l : List α} :
    L.Exec s (a :: l) s' ↔ ∃ s₁, L.Step s a s₁ ∧ L.Exec s₁ l s' := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨s₁, h₁, h₂⟩; exact .cons h₁ h₂

theorem exec_singleton_iff {s s' : σ} {a : α} : L.Exec s [a] s' ↔ L.Step s a s' := by
  rw [exec_cons_iff]
  constructor
  · rintro ⟨s₁, h₁, h₂⟩; rw [exec_nil_iff] at h₂; subst h₂; exact h₁
  · intro h; exact ⟨s', h, .nil _⟩

/-- A stable predicate is preserved by every execution. -/
theorem Exec.preserve {P : σ → Prop} (hP : L.Stable P) {s s' : σ} {l : List α}
    (h : L.Exec s l s') (hs : P s) : P s' := by
  induction h with
  | nil _ => exact hs
  | cons h₁ _ ih => exact ih (hP _ _ _ hs h₁)

/-- The inductive invariant principle: an inductive invariant holds in every
reachable state. -/
theorem Inductive.reachable {P : σ → Prop} (hP : L.Inductive P) {s : σ}
    (h : L.Reachable s) : P s := by
  obtain ⟨s₀, l, h₀, hl⟩ := h
  exact hl.preserve hP.step (hP.init _ h₀)

/-- Strengthening: to show that `P` holds in every reachable state, it is
enough to find an inductive invariant `Q` that implies `P`. -/
theorem invariant_of_inductive {P Q : σ → Prop} (hQ : L.Inductive Q)
    (hQP : ∀ s, Q s → P s) {s : σ} (h : L.Reachable s) : P s :=
  hQP s (hQ.reachable h)

/-- Relative stability: `P` is preserved by transitions taken from states that
satisfy an already established invariant `I`. -/
theorem Inductive.conj {I P : σ → Prop} (hI : L.Inductive I)
    (h₀ : ∀ s, L.Init s → P s) (hs : ∀ s a s', I s → P s → L.Step s a s' → P s') :
    L.Inductive (fun s => I s ∧ P s) where
  init s h := ⟨hI.init s h, h₀ s h⟩
  step s a s' h hst := ⟨hI.step s a s' h.1 hst, hs s a s' h.1 h.2 hst⟩

theorem Reachable.init {s : σ} (h : L.Init s) : L.Reachable s :=
  ⟨s, [], h, .nil _⟩

theorem Reachable.step {s s' : σ} {a : α} (h : L.Reachable s) (hs : L.Step s a s') :
    L.Reachable s' := by
  obtain ⟨s₀, l, h₀, hl⟩ := h
  exact ⟨s₀, l ++ [a], h₀, hl.append (.single hs)⟩

/-! ## Label maps, hiding, simulation and refinement -/

/-- Relabel a system through a map on labels: a transition labelled `b` exists
when a transition with some label `a` such that `f a = b` exists. Use it to
hide part of a label, such as an oracle choice. (Silent steps are handled by
`Simulation`, through a label map into `Option`.) -/
def relabel {β : Type} (L : LTS σ α) (f : α → β) : LTS σ β where
  Init := L.Init
  Step s b s' := ∃ a, f a = b ∧ L.Step s a s'

/-- A forward simulation of a concrete system `C` by an abstract system `A`,
through a label map `f`. A concrete transition labelled `a` is matched by one
abstract transition labelled `b` when `f a = some b`, and by no abstract
transition (stuttering) when `f a = none`. Invariants of `C` needed by the
proof are put in the relation `R`. -/
structure Simulation {σc σa αc αa : Type} (C : LTS σc αc) (A : LTS σa αa)
    (f : αc → Option αa) where
  /-- The simulation relation between concrete and abstract states. -/
  R : σc → σa → Prop
  /-- Every concrete initial state is related to an abstract initial state. -/
  init : ∀ sc, C.Init sc → ∃ sa, A.Init sa ∧ R sc sa
  /-- Every concrete step is matched by zero or one abstract step. -/
  step : ∀ sc sa a sc', R sc sa → C.Step sc a sc' →
    ∃ sa', A.Exec sa (f a).toList sa' ∧ R sc' sa'

/-- Refinement as trace inclusion: every trace of `C`, mapped through `f`
(silent labels removed), is a trace of `A`. -/
def Refines {σc σa αc αa : Type} (C : LTS σc αc) (A : LTS σa αa)
    (f : αc → Option αa) : Prop :=
  ∀ l, C.Traces l → A.Traces (l.filterMap f)

theorem filterMap_cons_eq {β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
  cases h : f a <;> simp [h]

namespace Simulation

variable {σc σa αc αa : Type} {C : LTS σc αc} {A : LTS σa αa} {f : αc → Option αa}

/-- A simulation lifts from steps to executions. -/
theorem exec (S : Simulation C A f) {sc sc' : σc} {sa : σa} {l : List αc}
    (hR : S.R sc sa) (h : C.Exec sc l sc') :
    ∃ sa', A.Exec sa (l.filterMap f) sa' ∧ S.R sc' sa' := by
  induction h generalizing sa with
  | nil _ => exact ⟨sa, .nil _, hR⟩
  | cons hs _ ih =>
    obtain ⟨sa₁, h₁, hR₁⟩ := S.step _ _ _ _ hR hs
    obtain ⟨sa₂, h₂, hR₂⟩ := ih hR₁
    exact ⟨sa₂, by rw [filterMap_cons_eq]; exact h₁.append h₂, hR₂⟩

/-- Soundness of simulation: a forward simulation implies trace inclusion. -/
theorem refines (S : Simulation C A f) : C.Refines A f := by
  rintro l ⟨sc₀, sc, h₀, hl⟩
  obtain ⟨sa₀, ha₀, hR⟩ := S.init sc₀ h₀
  obtain ⟨sa, ha, _⟩ := S.exec hR hl
  exact ⟨sa₀, sa, ha₀, ha⟩

end Simulation

/-- Refinement is reflexive (with the identity label map). -/
theorem Refines.refl (L : LTS σ α) : L.Refines L some := by
  intro l h; simpa using h

/-- Refinement is transitive: label maps compose. -/
theorem Refines.trans {σb σa αb αa : Type} {B : LTS σb αb} {A : LTS σa αa}
    {f : α → Option αb} {g : αb → Option αa} (h₁ : L.Refines B f) (h₂ : B.Refines A g) :
    L.Refines A (fun a => (f a).bind g) := by
  intro l hl
  have := h₂ _ (h₁ l hl)
  rwa [List.filterMap_filterMap] at this

end LTS

/-! ## Computable machines -/

/-- A deterministic, computable Mealy machine: from a state and an input it
computes the next state and the list of outputs emitted by the transition. -/
structure Machine (σ ι ο : Type) where
  /-- The initial state. -/
  init : σ
  /-- The transition function. -/
  step : σ → ι → σ × List ο

namespace Machine

variable {σ ι ο : Type} (m : Machine σ ι ο)

/-- Run a sequence of inputs; returns the final state and all outputs, in
order. -/
def run (s : σ) : List ι → σ × List ο
  | [] => (s, [])
  | i :: is =>
    let r₁ := m.step s i
    let r₂ := run r₁.1 is
    (r₂.1, r₁.2 ++ r₂.2)

/-- Run a sequence of inputs and record the trace: each input paired with the
outputs it caused. This is the label sequence of `toLTS`. -/
def trace (s : σ) : List ι → σ × List (ι × List ο)
  | [] => (s, [])
  | i :: is =>
    let r₁ := m.step s i
    let r₂ := trace r₁.1 is
    (r₂.1, (i, r₁.2) :: r₂.2)

/-- The relational view: labels are an input together with the outputs it
caused. -/
def toLTS : LTS σ (ι × List ο) where
  Init s := s = m.init
  Step s l s' := m.step s l.1 = (s', l.2)

/-- Replay an observed trace (for example a capture of a real system): feed the
recorded inputs and check that the machine emits exactly the recorded outputs.
Returns the final state, or `none` at the first divergence. -/
def replay [DecidableEq ο] (s : σ) : List (ι × List ο) → Option σ
  | [] => some s
  | (i, os) :: l =>
    let r := m.step s i
    if r.2 = os then replay r.1 l else none

/-- Index of the first step of an observed trace where the machine diverges
(useful to diagnose a failed replay), or `none` if the whole trace replays. -/
def firstDivergence [DecidableEq ο] (s : σ) : List (ι × List ο) → Option Nat
  | [] => none
  | (i, os) :: l =>
    let r := m.step s i
    if r.2 = os then (firstDivergence r.1 l).map (· + 1) else some 0

/-- A machine whose transitions depend on a dynamic choice `χ` (an
implementation-dependent decision, a scheduler, a random draw) supplied as part
of the input. Proving a property for every input sequence proves it for every
sequence of choices. -/
def ofOracle {χ : Type} (init : σ) (step : χ → σ → ι → σ × List ο) :
    Machine σ (ι × χ) ο where
  init := init
  step s ic := step ic.2 s ic.1

/-- Adapt the input type of a machine. -/
def comap {ι' : Type} (g : ι' → ι) : Machine σ ι' ο where
  init := m.init
  step s i := m.step s (g i)

/-- Adapt the output type of a machine. -/
def mapOut {ο' : Type} (g : ο → ο') : Machine σ ι ο' where
  init := m.init
  step s i := let r := m.step s i; (r.1, r.2.map g)

/-- A predicate preserved by every transition of the machine. -/
def Stable (P : σ → Prop) : Prop :=
  ∀ s i, P s → P (m.step s i).1

variable {m}

theorem run_nil (s : σ) : m.run s [] = (s, []) := rfl

theorem run_cons (s : σ) (i : ι) (is : List ι) :
    m.run s (i :: is) =
      ((m.run (m.step s i).1 is).1, (m.step s i).2 ++ (m.run (m.step s i).1 is).2) := rfl

theorem run_append (s : σ) (is₁ is₂ : List ι) :
    m.run s (is₁ ++ is₂) =
      ((m.run (m.run s is₁).1 is₂).1, (m.run s is₁).2 ++ (m.run (m.run s is₁).1 is₂).2) := by
  induction is₁ generalizing s with
  | nil => simp [run]
  | cons i is ih => simp [run, ih]

theorem trace_fst (s : σ) (is : List ι) : (m.trace s is).1 = (m.run s is).1 := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [trace, run, ih]

/-- The outputs of a run are the concatenation of the outputs of its trace. -/
theorem trace_outputs (s : σ) (is : List ι) :
    ((m.trace s is).2.map Prod.snd).flatten = (m.run s is).2 := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [trace, run, ih]

theorem trace_inputs (s : σ) (is : List ι) : (m.trace s is).2.map Prod.fst = is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [trace, ih]

theorem toLTS_step_iff {s s' : σ} {i : ι} {os : List ο} :
    m.toLTS.Step s (i, os) s' ↔ m.step s i = (s', os) := Iff.rfl

/-- The relational view is deterministic. -/
theorem toLTS_deterministic {s s₁ s₂ : σ} {i : ι} {os₁ os₂ : List ο}
    (h₁ : m.toLTS.Step s (i, os₁) s₁) (h₂ : m.toLTS.Step s (i, os₂) s₂) :
    s₁ = s₂ ∧ os₁ = os₂ := by
  simp only [toLTS] at h₁ h₂
  rw [h₁] at h₂
  simp only [Prod.mk.injEq] at h₂
  exact h₂

/-- Relational executions of a machine are exactly its computed traces. -/
theorem exec_iff_trace {s s' : σ} {l : List (ι × List ο)} :
    m.toLTS.Exec s l s' ↔ m.trace s (l.map Prod.fst) = (s', l) := by
  induction l generalizing s with
  | nil =>
    rw [LTS.exec_nil_iff]
    simp [trace, eq_comm]
  | cons a l ih =>
    obtain ⟨i, os⟩ := a
    rw [LTS.exec_cons_iff]
    simp only [List.map_cons, trace, Prod.mk.injEq, List.cons.injEq, true_and]
    constructor
    · rintro ⟨s₁, h₁, h₂⟩
      simp only [toLTS] at h₁
      rw [h₁]
      have := ih.mp h₂
      simp [this]
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨(m.step s i).1, ?_, ?_⟩
      · show m.step s i = _
        rw [← h₂]
      · apply ih.mpr
        rw [Prod.ext_iff]
        exact ⟨h₁, h₃⟩

/-- The computed trace is an execution of the relational view. -/
theorem exec_trace (s : σ) (is : List ι) :
    m.toLTS.Exec s (m.trace s is).2 (m.trace s is).1 := by
  apply exec_iff_trace.mpr
  rw [trace_inputs]

/-- Every computed trace from the initial state is a trace of `toLTS`. -/
theorem traces_trace (is : List ι) : m.toLTS.Traces (m.trace m.init is).2 :=
  ⟨m.init, _, rfl, exec_trace _ _⟩

theorem reachable_run (is : List ι) : m.toLTS.Reachable (m.run m.init is).1 := by
  rw [← trace_fst]
  exact ⟨m.init, _, rfl, exec_trace _ _⟩

/-- Replay soundness and completeness: an observed trace replays to `s'` exactly
when it is an execution of the machine. -/
theorem replay_iff [DecidableEq ο] {s s' : σ} {l : List (ι × List ο)} :
    m.replay s l = some s' ↔ m.toLTS.Exec s l s' := by
  induction l generalizing s with
  | nil => simp [replay, LTS.exec_nil_iff]
  | cons a l ih =>
    obtain ⟨i, os⟩ := a
    rw [LTS.exec_cons_iff]
    simp only [replay]
    constructor
    · intro h
      split at h
      · next heq =>
        refine ⟨(m.step s i).1, ?_, ih.mp h⟩
        show m.step s i = _
        rw [← heq]
      · simp at h
    · rintro ⟨s₁, h₁, h₂⟩
      simp only [toLTS] at h₁
      rw [h₁]
      simp [ih.mpr h₂]

theorem Stable.toLTS {P : σ → Prop} (h : m.Stable P) : m.toLTS.Stable P := by
  rintro s ⟨i, os⟩ s' hs hst
  simp only [Machine.toLTS] at hst
  have := h s i hs
  rw [hst] at this
  exact this

theorem Stable.run {P : σ → Prop} (h : m.Stable P) {s : σ} (hs : P s) (is : List ι) :
    P (m.run s is).1 := by
  induction is generalizing s with
  | nil => exact hs
  | cons i is ih => exact ih (h s i hs)

/-- Invariant principle for machines: a stable predicate that holds initially
holds after every run from the initial state. -/
theorem invariant {P : σ → Prop} (h₀ : P m.init) (h : m.Stable P) (is : List ι) :
    P (m.run m.init is).1 :=
  h.run h₀ is

/-- Build a simulation of a machine `C` by an abstract system `A` from an
abstraction function `abs` and an invariant `I` of `C`: each concrete step
from a state satisfying `I` preserves `I` and is matched by the mapped abstract
step (or stutters). -/
def simulationOfAbs {σa αa : Type} {A : LTS σa αa} {f : ι × List ο → Option αa}
    (I : σ → Prop) (abs : σ → σa) (hinit : I m.init ∧ A.Init (abs m.init))
    (hstep : ∀ s i, I s →
      I (m.step s i).1 ∧ A.Exec (abs s) (f (i, (m.step s i).2)).toList (abs (m.step s i).1)) :
    LTS.Simulation m.toLTS A f where
  R sc sa := I sc ∧ sa = abs sc
  init sc h := by
    simp only [Machine.toLTS] at h
    subst h
    exact ⟨abs m.init, hinit.2, hinit.1, rfl⟩
  step := by
    rintro sc sa ⟨i, os⟩ sc' ⟨hI, rfl⟩ hst
    simp only [Machine.toLTS] at hst
    obtain ⟨h₁, h₂⟩ := hstep sc i hI
    rw [hst] at h₁ h₂
    exact ⟨abs sc', h₂, h₁, rfl⟩

end Machine

end FiveGLean.Core
