/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS

/-!
# Conformance of implementations to a computable machine

In plain words: several layer 2 specifications show figures of the internal structure of a
sublayer and say that the figure "should not restrict implementation". What a specification
fixes is the behaviour at the interfaces, not the internal decomposition. This module defines
that notion for `Machine`s: an implementation conforms to a reference machine when it produces
the same outputs for every sequence of inputs, whatever its internal state is, and a simulation
(a map from the implementation's states to the reference's states that commutes with the
steps) is a sufficient proof.
-/

namespace FiveGLean.Core

namespace Machine

variable {σ σ' ι ο : Type}

/-- Observational equivalence: the same outputs for every input sequence, from the initial
states. -/
def ObsEq (m : Machine σ ι ο) (m' : Machine σ' ι ο) : Prop :=
  ∀ is : List ι, (m.run m.init is).2 = (m'.run m'.init is).2

theorem ObsEq.refl (m : Machine σ ι ο) : m.ObsEq m := fun _ => rfl

theorem ObsEq.symm {m : Machine σ ι ο} {m' : Machine σ' ι ο} (h : m.ObsEq m') : m'.ObsEq m :=
  fun is => (h is).symm

theorem ObsEq.trans {σ'' : Type} {m : Machine σ ι ο} {m' : Machine σ' ι ο}
    {m'' : Machine σ'' ι ο} (h : m.ObsEq m') (h' : m'.ObsEq m'') : m.ObsEq m'' :=
  fun is => (h is).trans (h' is)

/-- A simulation of the reference `m` by the implementation `m'`. -/
structure Sim (m' : Machine σ' ι ο) (m : Machine σ ι ο) where
  abs : σ' → σ
  init_eq : abs m'.init = m.init
  step_eq : ∀ s i, (abs (m'.step s i).1, (m'.step s i).2) = m.step (abs s) i

/-- Running commutes with the simulation, so the outputs agree. -/
theorem Sim.run_eq {m' : Machine σ' ι ο} {m : Machine σ ι ο} (S : Sim m' m) (s : σ')
    (is : List ι) :
    (S.abs (m'.run s is).1, (m'.run s is).2) = m.run (S.abs s) is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have h := S.step_eq s i
    have h1 : S.abs (m'.step s i).1 = (m.step (S.abs s) i).1 := congrArg Prod.fst h
    have h2 : (m'.step s i).2 = (m.step (S.abs s) i).2 := congrArg Prod.snd h
    simp only [run]
    have := ih (m'.step s i).1
    rw [h1] at this
    have h3 := congrArg Prod.fst this
    have h4 := congrArg Prod.snd this
    simp only at h3 h4
    exact Prod.ext h3 (by simp only [h2, h4])

/-- A machine simulated by an implementation is observationally equal to it: the internal
state of an implementation is free as long as a simulation exists. -/
theorem Sim.obsEq {m' : Machine σ' ι ο} {m : Machine σ ι ο} (S : Sim m' m) : m'.ObsEq m := by
  intro is
  have := S.run_eq m'.init is
  rw [S.init_eq] at this
  exact congrArg Prod.snd this

/-- A machine with an extra implementation-private component `aux` in its state (a cache, a
statistics counter, a different data structure...), updated arbitrarily by the inputs. -/
def withAux (m : Machine σ ι ο) {α : Type} (a₀ : α) (upd : α → ι → α) : Machine (σ × α) ι ο where
  init := (m.init, a₀)
  step s i := let r := m.step s.1 i; ((r.1, upd s.2 i), r.2)

/-- An implementation-private component never changes the observable behaviour. -/
theorem withAux_obsEq (m : Machine σ ι ο) {α : Type} (a₀ : α) (upd : α → ι → α) :
    (m.withAux a₀ upd).ObsEq m :=
  Sim.obsEq { abs := Prod.fst, init_eq := rfl, step_eq := fun _ _ => rfl }

/-- Several instances of one machine side by side, indexed by a number (for example the PDCP
entities of a UE, one per radio bearer): each input is addressed to one instance and the
others are untouched. -/
def family (m : Machine σ ι ο) : Machine (Nat → σ) (Nat × ι) (Nat × ο) where
  init := fun _ => m.init
  step u i :=
    let r := m.step (u i.1) i.2
    (fun n => if n = i.1 then r.1 else u n, r.2.map (i.1, ·))

theorem family_other (m : Machine σ ι ο) (u : Nat → σ) (i : Nat × ι) (n : Nat) (h : n ≠ i.1) :
    (m.family.step u i).1 n = u n := by
  simp [family, h]

theorem family_same (m : Machine σ ι ο) (u : Nat → σ) (i : Nat × ι) :
    (m.family.step u i).1 i.1 = (m.step (u i.1) i.2).1 := by
  simp [family]

end Machine

end FiveGLean.Core
