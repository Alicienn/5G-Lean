/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.MultiHopProcedures
import Mathlib.Logic.Function.Basic

/-!
# A multi-hop relay chain of any length (clauses 8b.2.2 and 8b.2.3)

Node `0` is the remote UE, node `n` the multi-hop relay and the nodes between them are
intermediate relays. Link `i` joins node `i` (child) to node `i + 1` (parent). The
establishment follows model B: a relay secures the link with its child only once its own
link towards the multi-hop relay is accepted.

The environment decides the order of events. A packet stays on the air after delivery, so
duplicates and reordering are included; any packet can be lost; any node can lose its
parent or drop its child at any time. Releasing the child link when the parent link is gone
(cause #4) is a choice of this model: the specification lets an intermediate relay reselect
or send an indication instead.

The theorems hold for every chain length, authorisation assignment and event sequence.
-/

namespace FiveGLean.TS24554.MultiHop.Chain

open Procedures ModelB

/-! ## The path has no loop -/

/-- With distinct relays on the path, the next hop of each relay is the following entry, so
forwarding walks the path once and stops at its end. -/
theorem nextHop_follows_path (path : List Hop) (nodup : (path.map (·.userInfo)).Nodup) :
    ∀ (k : Nat) (h : k < path.length),
      nextHop path[k].userInfo path = (path[k + 1]?).map (·.userInfo) := by
  induction path with
  | nil => intro k h; simp at h
  | cons a t ih =>
    intro k h
    cases t with
    | nil =>
      have k0 : k = 0 := by simp at h; omega
      subst k0
      simp [nextHop]
    | cons b r =>
      rw [List.map_cons, List.nodup_cons] at nodup
      cases k with
      | zero => simp [nextHop]
      | succ m =>
        have hm : m < (b :: r).length := by simpa using h
        have ne : a.userInfo ≠ ((b :: r)[m]).userInfo := by
          intro e
          exact nodup.1 (e ▸ List.mem_map_of_mem (List.getElem_mem hm))
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
        rw [nextHop, ite_eq_right ne]
        exact ih nodup.2 m hm

/-- The specification gives no rule against a relay appearing twice on a path of model B
discovery (see AMB-2455414); such a path would send the request around a loop. -/
theorem repeated_relay_loops :
    nextHop 1 [⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩] = some 2 ∧
    nextHop 2 [⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩] = some 1 := by decide

/-! ## The chain -/

/-- The link of a node towards its parent. -/
inductive Up where
  | idle | requested | linked | released
  deriving Repr, DecidableEq

/-- The link of a node towards its child. -/
inductive Down where
  | none | pending | linked | released
  deriving Repr, DecidableEq

structure Node where
  up : Up := .idle
  down : Down := .none
  /-- History: the link to the parent has been accepted at some time. -/
  wasUp : Bool := false
  deriving Repr, DecidableEq

/-- The messages of link `i`: the request goes up, the accept and the release come down. -/
inductive Packet where
  | request (i : Nat)
  | accept (i : Nat)
  | release (i : Nat)
  deriving Repr, DecidableEq

structure World where
  nodes : Nat → Node := fun _ => {}
  net : List Packet := []
  /-- History: the packets that were lost. -/
  lost : List Packet := []

def World.set (w : World) (k : Nat) (v : Node) : World :=
  { w with nodes := Function.update w.nodes k v }

def World.send (w : World) (p : Packet) : World := { w with net := p :: w.net }

/-- A node gives up the link to its child and tells it with cause #4. -/
def closeChild (w : World) (k : Nat) : World :=
  if (w.nodes k).down = .pending ∨ (w.nodes k).down = .linked then
    (w.set k { w.nodes k with down := .released }).send (.release (k - 1))
  else w

/-- A node loses the link to its parent, by a release or because the parent no longer
answers; it then releases its child. -/
def loseParent (w : World) (k : Nat) : World :=
  if (w.nodes k).up = .requested ∨ (w.nodes k).up = .linked then
    closeChild (w.set k { w.nodes k with up := .released }) k
  else w

/-- A request of an authorised child to an authorised parent: the multi-hop relay, or a
relay already linked upwards, accepts; another relay first asks its own parent. -/
def onRequest (n : Nat) (auth : Nat → Bool) (w : World) (i : Nat) : World :=
  if i < n ∧ auth i = true ∧ auth (i + 1) = true ∧ (w.nodes (i + 1)).down = .none then
    if i + 1 = n ∨ (w.nodes (i + 1)).up = .linked then
      (w.set (i + 1) { w.nodes (i + 1) with down := .linked }).send (.accept i)
    else if (w.nodes (i + 1)).up = .idle then
      (w.set (i + 1) { w.nodes (i + 1) with up := .requested, down := .pending }).send
        (.request (i + 1))
    else w
  else w

/-- An accept from the parent: the node is linked upwards and, if a child waits, accepts
it. -/
def onAccept (w : World) (i : Nat) : World :=
  if (w.nodes i).up = .requested then
    if (w.nodes i).down = .pending then
      (w.set i { up := .linked, down := .linked, wasUp := true }).send (.accept (i - 1))
    else w.set i { w.nodes i with up := .linked, wasUp := true }
  else w

def onPacket (n : Nat) (auth : Nat → Bool) (w : World) : Packet → World
  | .request i => onRequest n auth w i
  | .accept i => onAccept w i
  | .release i => loseParent w i

inductive Event where
  | start
  | deliver (p : Packet)
  | drop (p : Packet)
  | loseParent (k : Nat)
  | dropChild (k : Nat)
  deriving Repr, DecidableEq

def step (n : Nat) (auth : Nat → Bool) (w : World) : Event → World
  | .start =>
    if 0 < n ∧ (w.nodes 0).up = .idle then
      (w.set 0 { w.nodes 0 with up := .requested }).send (.request 0)
    else w
  | .deliver p => if p ∈ w.net then onPacket n auth w p else w
  | .drop p =>
    if p ∈ w.net then { w with net := w.net.erase p, lost := p :: w.lost } else w
  | .loseParent k => Chain.loseParent w k
  | .dropChild k => closeChild w k

def run (n : Nat) (auth : Nat → Bool) (w : World) (es : List Event) : World :=
  es.foldl (step n auth) w

/-! ## Invariant -/

/-- What an accept of link `i` stands for: both ends are authorised and the parent was
itself linked upwards, unless it is the multi-hop relay. -/
def Good (n : Nat) (auth : Nat → Bool) (w : World) (i : Nat) : Prop :=
  i < n ∧ auth i = true ∧ auth (i + 1) = true ∧ (i + 1 < n → (w.nodes (i + 1)).wasUp = true)

structure Inv (n : Nat) (auth : Nat → Bool) (w : World) : Prop where
  accept : ∀ i, Packet.accept i ∈ w.net → Good n auth w i
  was : ∀ i, (w.nodes i).wasUp = true → Good n auth w i
  pending : ∀ j, (w.nodes j).down = .pending →
    0 < j ∧ j < n ∧ auth (j - 1) = true ∧ auth j = true
  linked : ∀ i, (w.nodes i).up = .linked → (w.nodes i).wasUp = true
  /-- A child whose parent gave up the link has released it, or the release is on the air,
  or it was lost. -/
  release : ∀ i, (w.nodes (i + 1)).down = .released →
    (w.nodes i).up = .released ∨ Packet.release i ∈ w.net ∨ Packet.release i ∈ w.lost

theorem inv_init (n : Nat) (auth : Nat → Bool) : Inv n auth {} :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- A change of one node that keeps its history preserves what accepts stand for. -/
theorem Good.mono {n : Nat} {auth : Nat → Bool} {w w' : World} {i : Nat}
    (h : Good n auth w i) (m : ∀ k, (w.nodes k).wasUp = true → (w'.nodes k).wasUp = true) :
    Good n auth w' i :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => m _ (h.2.2.2 l)⟩

theorem inv_closeChild {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (k : Nat) : Inv n auth (closeChild w k) := by
  unfold closeChild
  split
  case isFalse => exact h
  have m : ∀ j, (w.nodes j).wasUp = true →
      (((w.set k { w.nodes k with down := .released }).send (.release (k - 1))).nodes j).wasUp
        = true := by
    intro j hj
    simp only [World.send, World.set, Function.update_apply]
    split
    · subst j; exact hj
    · exact hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [World.send, World.set] at hi
    exact (h.accept i hi).mono m
  · intro i hi
    simp only [World.send, World.set, Function.update_apply] at hi
    split at hi
    · subst i; exact (h.was k hi).mono m
    · exact (h.was i hi).mono m
  · intro j hj
    simp only [World.send, World.set, Function.update_apply] at hj
    split at hj
    · cases hj
    · exact h.pending j hj
  · intro i hi
    simp only [World.send, World.set, Function.update_apply] at hi ⊢
    split at hi
    · subst i
      simp only [ite_true]
      exact h.linked k hi
    · rename_i ne
      simp only [ne, ite_false]
      exact h.linked i hi
  · intro i hi
    have up : (((w.set k { w.nodes k with down := .released }).send
        (.release (k - 1))).nodes i).up = (w.nodes i).up := by
      simp only [World.send, World.set, Function.update_apply]
      split
      · subst i; rfl
      · rfl
    rw [up]
    by_cases e : i + 1 = k
    · have : k - 1 = i := by omega
      exact Or.inr (Or.inl (by simp [World.send, World.set, this]))
    · have old : (w.nodes (i + 1)).down = .released := by
        simpa [World.send, World.set, Function.update_apply, e] using hi
      rcases h.release i old with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ a))
      · exact Or.inr (Or.inr a)

/-- Marking the parent link released preserves the invariant. -/
theorem inv_releaseUp {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (k : Nat) : Inv n auth (w.set k { w.nodes k with up := .released }) := by
  have m : ∀ j, (w.nodes j).wasUp = true →
      ((w.set k { w.nodes k with up := .released }).nodes j).wasUp = true := by
    intro j hj
    simp only [World.set, Function.update_apply]
    split
    · subst j; exact hj
    · exact hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (h.accept i hi).mono m
  · intro i hi
    simp only [World.set, Function.update_apply] at hi
    split at hi
    · subst i; exact (h.was k hi).mono m
    · exact (h.was i hi).mono m
  · intro j hj
    simp only [World.set, Function.update_apply] at hj
    split at hj
    · subst j; exact h.pending k hj
    · exact h.pending j hj
  · intro i hi
    simp only [World.set, Function.update_apply] at hi ⊢
    split at hi
    · cases hi
    · rename_i ne
      simp only [ne, ite_false]
      exact h.linked i hi
  · intro i hi
    have old : (w.nodes (i + 1)).down = .released := by
      simp only [World.set, Function.update_apply] at hi
      split at hi
      · rename_i e; rw [e]; exact hi
      · exact hi
    rcases h.release i old with a | a | a
    · refine Or.inl ?_
      simp only [World.set, Function.update_apply]
      split
      · rfl
      · exact a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr a)

theorem inv_loseParent {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (k : Nat) : Inv n auth (loseParent w k) := by
  unfold loseParent
  split
  · exact inv_closeChild (inv_releaseUp h k) k
  · exact h

theorem inv_onRequest {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (i : Nat) : Inv n auth (onRequest n auth w i) := by
  unfold onRequest
  split
  case isFalse => exact h
  rename_i c
  obtain ⟨hi, ai, aj, dn⟩ := c
  split
  · rename_i ready
    have m : ∀ j, (w.nodes j).wasUp = true →
        (((w.set (i + 1) { w.nodes (i + 1) with down := .linked }).send
          (.accept i)).nodes j).wasUp = true := by
      intro j hj
      simp only [World.send, World.set, Function.update_apply]
      split
      · subst j; exact hj
      · exact hj
    have good : Good n auth w i := by
      refine ⟨hi, ai, aj, fun l => ?_⟩
      rcases ready with e | e
      · omega
      · exact h.linked _ e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [World.send, World.set] at hx
      rcases hx with rfl | hx
      · exact good.mono m
      · exact (h.accept x hx).mono m
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx
      split at hx
      · subst x; exact (h.was _ hx).mono m
      · exact (h.was x hx).mono m
    · intro j hj
      simp only [World.send, World.set, Function.update_apply] at hj
      split at hj
      · cases hj
      · exact h.pending j hj
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx ⊢
      split at hx
      · subst x
        simp only [ite_true]
        exact h.linked _ hx
      · rename_i ne
        simp only [ne, ite_false]
        exact h.linked x hx
    · intro x hx
      have old : (w.nodes (x + 1)).down = .released := by
        simp only [World.send, World.set, Function.update_apply] at hx
        split at hx
        · cases hx
        · exact hx
      have up : (((w.set (i + 1) { w.nodes (i + 1) with down := .linked }).send
          (.accept i)).nodes x).up = (w.nodes x).up := by
        simp only [World.send, World.set, Function.update_apply]
        split
        · subst x; rfl
        · rfl
      rw [up]
      rcases h.release x old with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ a))
      · exact Or.inr (Or.inr a)
  · rename_i ready
    split
    case isFalse => exact h
    rename_i idle
    have below : i + 1 < n := by
      have : i + 1 ≠ n := fun e => ready (Or.inl e)
      omega
    have m : ∀ j, (w.nodes j).wasUp = true →
        (((w.set (i + 1) { w.nodes (i + 1) with up := .requested, down := .pending }).send
          (.request (i + 1))).nodes j).wasUp = true := by
      intro j hj
      simp only [World.send, World.set, Function.update_apply]
      split
      · subst j; exact hj
      · exact hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [World.send, World.set] at hx
      exact (h.accept x hx).mono m
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx
      split at hx
      · subst x; exact (h.was _ hx).mono m
      · exact (h.was x hx).mono m
    · intro j hj
      simp only [World.send, World.set, Function.update_apply] at hj
      split at hj
      · subst j
        exact ⟨Nat.succ_pos _, below, ai, aj⟩
      · exact h.pending j hj
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx ⊢
      split at hx
      · cases hx
      · rename_i ne
        simp only [ne, ite_false]
        exact h.linked x hx
    · intro x hx
      have old : (w.nodes (x + 1)).down = .released := by
        simp only [World.send, World.set, Function.update_apply] at hx
        split at hx
        · cases hx
        · exact hx
      rcases h.release x old with a | a | a
      · refine Or.inl ?_
        simp only [World.send, World.set, Function.update_apply]
        split
        · subst x; rw [idle] at a; cases a
        · exact a
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ a))
      · exact Or.inr (Or.inr a)

theorem inv_onAccept {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (i : Nat) (on : Packet.accept i ∈ w.net) : Inv n auth (onAccept w i) := by
  unfold onAccept
  split
  case isFalse => exact h
  rename_i req
  have good := h.accept i on
  split
  · rename_i pend
    have p := h.pending i pend
    have m : ∀ j, (w.nodes j).wasUp = true →
        (((w.set i { up := .linked, down := .linked, wasUp := true }).send
          (.accept (i - 1))).nodes j).wasUp = true := by
      intro j hj
      simp only [World.send, World.set, Function.update_apply]
      split
      · rfl
      · exact hj
    have child : Good n auth ((w.set i { up := .linked, down := .linked, wasUp := true }).send
        (.accept (i - 1))) (i - 1) := by
      have e : i - 1 + 1 = i := by omega
      refine ⟨by omega, p.2.2.1, by rw [e]; exact p.2.2.2, fun _ => ?_⟩
      simp [World.send, World.set, e]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [World.send, World.set] at hx
      rcases hx with rfl | hx
      · exact child
      · exact (h.accept x hx).mono m
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx
      split at hx
      · subst x; exact good.mono m
      · exact (h.was x hx).mono m
    · intro j hj
      simp only [World.send, World.set, Function.update_apply] at hj
      split at hj
      · cases hj
      · exact h.pending j hj
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx ⊢
      split at hx
      · rename_i e
        simp only [e, ite_true]
      · rename_i ne
        simp only [ne, ite_false]
        exact h.linked x hx
    · intro x hx
      have old : (w.nodes (x + 1)).down = .released := by
        simp only [World.send, World.set, Function.update_apply] at hx
        split at hx
        · cases hx
        · exact hx
      rcases h.release x old with a | a | a
      · refine Or.inl ?_
        simp only [World.send, World.set, Function.update_apply]
        split
        · subst x; rw [req] at a; cases a
        · exact a
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ a))
      · exact Or.inr (Or.inr a)
  · rename_i pend
    have m : ∀ j, (w.nodes j).wasUp = true →
        ((w.set i { w.nodes i with up := .linked, wasUp := true }).nodes j).wasUp = true := by
      intro j hj
      simp only [World.set, Function.update_apply]
      split
      · rfl
      · exact hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (h.accept x hx).mono m
    · intro x hx
      simp only [World.set, Function.update_apply] at hx
      split at hx
      · subst x; exact good.mono m
      · exact (h.was x hx).mono m
    · intro j hj
      simp only [World.set, Function.update_apply] at hj
      split at hj
      · exact absurd hj pend
      · exact h.pending j hj
    · intro x hx
      simp only [World.set, Function.update_apply] at hx ⊢
      split at hx
      · rename_i e
        simp only [e, ite_true]
      · rename_i ne
        simp only [ne, ite_false]
        exact h.linked x hx
    · intro x hx
      have old : (w.nodes (x + 1)).down = .released := by
        simp only [World.set, Function.update_apply] at hx
        split at hx
        · rename_i e; rw [e]; exact hx
        · exact hx
      rcases h.release x old with a | a | a
      · refine Or.inl ?_
        simp only [World.set, Function.update_apply]
        split
        · subst x; rw [req] at a; cases a
        · exact a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a)

theorem inv_step {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w) (e : Event) :
    Inv n auth (step n auth w e) := by
  cases e with
  | start =>
    simp only [step]
    split
    case isFalse => exact h
    rename_i c
    have m : ∀ j, (w.nodes j).wasUp = true →
        (((w.set 0 { w.nodes 0 with up := .requested }).send (.request 0)).nodes j).wasUp
          = true := by
      intro j hj
      simp only [World.send, World.set, Function.update_apply]
      split
      · subst j; exact hj
      · exact hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [World.send, World.set] at hx
      exact (h.accept x hx).mono m
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx
      split at hx
      · subst x; exact (h.was _ hx).mono m
      · exact (h.was x hx).mono m
    · intro j hj
      simp only [World.send, World.set, Function.update_apply] at hj
      split at hj
      · subst j; exact h.pending 0 hj
      · exact h.pending j hj
    · intro x hx
      simp only [World.send, World.set, Function.update_apply] at hx ⊢
      split at hx
      · cases hx
      · rename_i ne
        simp only [ne, ite_false]
        exact h.linked x hx
    · intro x hx
      have old : (w.nodes (x + 1)).down = .released := by
        simp only [World.send, World.set, Function.update_apply] at hx
        split at hx
        · rename_i e; omega
        · exact hx
      rcases h.release x old with a | a | a
      · refine Or.inl ?_
        simp only [World.send, World.set, Function.update_apply]
        split
        · subst x; rw [c.2] at a; cases a
        · exact a
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ a))
      · exact Or.inr (Or.inr a)
  | deliver p =>
    simp only [step]
    split
    case isFalse => exact h
    rename_i on
    cases p with
    | request i => exact inv_onRequest h i
    | accept i => exact inv_onAccept h i on
    | release i => exact inv_loseParent h i
  | drop p =>
    simp only [step]
    split
    case isFalse => exact h
    refine ⟨?_, h.was, h.pending, h.linked, ?_⟩
    · intro x hx
      exact h.accept x (List.mem_of_mem_erase hx)
    · intro x hx
      rcases h.release x hx with a | a | a
      · exact Or.inl a
      · by_cases q : Packet.release x = p
        · exact Or.inr (Or.inr (by rw [q]; exact List.mem_cons_self))
        · exact Or.inr (Or.inl ((List.mem_erase_of_ne q).2 a))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ a))
  | loseParent k => exact inv_loseParent h k
  | dropChild k => exact inv_closeChild h k

theorem inv_run {n : Nat} {auth : Nat → Bool} (es : List Event) :
    ∀ w, Inv n auth w → Inv n auth (run n auth w es) := by
  induction es with
  | nil => intro w h; exact h
  | cons e t ih => intro w h; exact ih _ (inv_step h e)

/-! ## No end-to-end link without authorisation on every hop -/

theorem wasUp_path {n : Nat} {auth : Nat → Bool} {w : World} (h : Inv n auth w)
    (base : (w.nodes 0).wasUp = true) : ∀ i, i < n → (w.nodes i).wasUp = true := by
  intro i
  induction i with
  | zero => intro _; exact base
  | succ m ih =>
    intro hm
    exact (h.was m (ih (by omega))).2.2.2 hm

/-- When the remote UE is linked, after any sequence of events, every hop up to the
multi-hop relay has been established between authorised nodes. -/
theorem remote_link_needs_whole_path (n : Nat) (auth : Nat → Bool) (es : List Event)
    (h : ((run n auth {} es).nodes 0).up = .linked) :
    ∀ i < n, auth i = true ∧ auth (i + 1) = true ∧
      ((run n auth {} es).nodes i).wasUp = true := by
  have inv := inv_run (n := n) (auth := auth) es {} (inv_init n auth)
  intro i hi
  have was := wasUp_path inv (inv.linked 0 h) i hi
  have g := inv.was i was
  exact ⟨g.2.1, g.2.2.1, was⟩

/-- One unauthorised node on the path, whatever its position, keeps the remote UE from ever
being linked. -/
theorem unauthorised_node_blocks (n : Nat) (auth : Nat → Bool) (es : List Event) (k : Nat)
    (hn : 0 < n) (hk : k ≤ n) (no : auth k = false) :
    ((run n auth {} es).nodes 0).up ≠ .linked := by
  intro h
  have path := remote_link_needs_whole_path n auth es h
  by_cases e : k < n
  · rw [(path k e).1] at no; cases no
  · have last : n - 1 + 1 = k := by omega
    have := (path (n - 1) (by omega)).2.1
    rw [last, no] at this
    cases this

/-! ## Releases travel down the chain -/

/-- A parent that gave up a link never leaves its child without a trace: the child has
released it, or the release is on the air or was lost. -/
theorem release_reaches_or_is_lost (n : Nat) (auth : Nat → Bool) (es : List Event) (i : Nat)
    (h : ((run n auth {} es).nodes (i + 1)).down = .released) :
    ((run n auth {} es).nodes i).up = .released ∨
      Packet.release i ∈ (run n auth {} es).net ∨
      Packet.release i ∈ (run n auth {} es).lost :=
  (inv_run (n := n) (auth := auth) es {} (inv_init n auth)).release i h

/-- A released parent link stays released, so duplicates and late messages cannot revive
it. -/
theorem released_is_final (n : Nat) (auth : Nat → Bool) (w : World) (e : Event) (k : Nat)
    (h : (w.nodes k).up = .released) : ((step n auth w e).nodes k).up = .released := by
  have close : ∀ (w : World) (j : Nat), (w.nodes k).up = .released →
      ((closeChild w j).nodes k).up = .released := by
    intro w j hw
    unfold closeChild
    split
    · simp only [World.send, World.set, Function.update_apply]
      split
      · subst k; exact hw
      · exact hw
    · exact hw
  have lose : ∀ (w : World) (j : Nat), (w.nodes k).up = .released →
      ((loseParent w j).nodes k).up = .released := by
    intro w j hw
    unfold loseParent
    split
    · apply close
      simp only [World.set, Function.update_apply]
      split
      · rfl
      · exact hw
    · exact hw
  cases e with
  | start =>
    simp only [step]
    split
    · rename_i c
      simp only [World.send, World.set, Function.update_apply]
      split
      · subst k; rw [c.2] at h; cases h
      · exact h
    · exact h
  | deliver p =>
    simp only [step]
    split
    case isFalse => exact h
    cases p with
    | request i =>
      simp only [onPacket, onRequest]
      split
      case isFalse => exact h
      split
      · simp only [World.send, World.set, Function.update_apply]
        split
        · subst k; exact h
        · exact h
      · split
        case isFalse => exact h
        rename_i idle
        simp only [World.send, World.set, Function.update_apply]
        split
        · subst k; rw [idle] at h; cases h
        · exact h
    | accept i =>
      simp only [onPacket, onAccept]
      split
      case isFalse => exact h
      rename_i req
      have ne : k ≠ i := by
        intro e; rw [e, req] at h; cases h
      split <;> simp [World.send, World.set, ne, h]
    | release i => exact lose w i h
  | drop p =>
    simp only [step]
    split <;> exact h
  | loseParent j => exact lose w j h
  | dropChild j => exact close w j h

/-- The nodes `0` to `j` stand on an established chain. -/
def Established (w : World) (j : Nat) : Prop :=
  (∀ i ≤ j, (w.nodes i).up = .linked) ∧ (∀ i, 0 < i → i ≤ j → (w.nodes i).down = .linked)

/-- The release of the link above node `j`, then the delivery of each release below. -/
def cascade : Nat → List Event
  | 0 => [.loseParent 0]
  | j + 1 => .loseParent (j + 1) :: .deliver (.release j) :: (cascade j).tail

/-- What one node does on losing its parent in an established chain. -/
theorem lose_established (w : World) (j : Nat) (e : Established w (j + 1)) :
    let w' := loseParent w (j + 1)
    (w'.nodes (j + 1)).up = .released ∧ Packet.release j ∈ w'.net ∧ Established w' j := by
  have up := e.1 (j + 1) (Nat.le_refl _)
  have down := e.2 (j + 1) (Nat.succ_pos _) (Nat.le_refl _)
  have shape : loseParent w (j + 1) =
      ((w.set (j + 1) { w.nodes (j + 1) with up := .released }).set (j + 1)
        { w.nodes (j + 1) with up := .released, down := .released }).send (.release j) := by
    simp [loseParent, closeChild, up, down, World.set]
  rw [shape]
  refine ⟨by simp [World.send, World.set], by simp [World.send], ?_, ?_⟩
  · intro i hi
    have ne : i ≠ j + 1 := by omega
    simp only [World.send, World.set, Function.update_apply, ne, ite_false]
    exact e.1 i (by omega)
  · intro i pos hi
    have ne : i ≠ j + 1 := by omega
    simp only [World.send, World.set, Function.update_apply, ne, ite_false]
    exact e.2 i pos (by omega)

/-- On an established chain of any length, losing the link at node `j` and delivering the
releases clears every link from the remote UE up to that node. -/
theorem cascade_releases_all (n : Nat) (auth : Nat → Bool) :
    ∀ (j : Nat) (w : World), Established w j →
      ∀ i ≤ j, ((run n auth w (cascade j)).nodes i).up = .released := by
  have final : ∀ (es : List Event) (w : World) (k : Nat), (w.nodes k).up = .released →
      ((run n auth w es).nodes k).up = .released := by
    intro es
    induction es with
    | nil => intro w k h; exact h
    | cons a t ih => intro w k h; exact ih _ k (released_is_final n auth w a k h)
  intro j
  induction j with
  | zero =>
    intro w e i hi
    have i0 : i = 0 := by omega
    subst i0
    have up := e.1 0 (Nat.le_refl _)
    have : ((loseParent w 0).nodes 0).up = .released := by
      unfold loseParent closeChild
      simp only [up, or_true, ite_true]
      split <;> simp [World.send, World.set]
    exact this
  | succ j ih =>
    intro w e i hi
    obtain ⟨top, on, below⟩ := lose_established w j e
    have head : cascade j = .loseParent j :: (cascade j).tail := by cases j <;> rfl
    have same : run n auth w (cascade (j + 1)) =
        run n auth (loseParent w (j + 1)) (cascade j) := by
      rw [head]
      simp [cascade, run, step, onPacket, on]
    rw [same]
    by_cases l : i ≤ j
    · exact ih _ below i l
    · have ij : i = j + 1 := by omega
      subst ij
      exact final _ _ _ top

/-! ## Runs on a chain of three hops -/

private def all : Nat → Bool := fun _ => true

private def setup : List Event :=
  [.start, .deliver (.request 0), .deliver (.request 1), .deliver (.request 2),
    .deliver (.accept 2), .deliver (.accept 1), .deliver (.accept 0)]

private def ups (w : World) : List Up := (List.range 3).map (fun i => (w.nodes i).up)

#guard ups (run 3 all {} setup) = [.linked, .linked, .linked]

#guard ups (run 3 all {} (setup ++ cascade 2)) = [.released, .released, .released]

-- A lost release: the node below keeps its link until it notices that the parent is gone.
#guard ups (run 3 all {} (setup ++ [.loseParent 2, .drop (.release 1)])) =
  [.linked, .linked, .released]

#guard ups (run 3 all {} (setup ++ [.loseParent 2, .drop (.release 1), .loseParent 1,
  .deliver (.release 0)])) = [.released, .released, .released]

-- The second relay is not authorised: the remote UE stays without a link.
#guard ups (run 3 (fun k => k != 2) {} setup) = [.requested, .requested, .idle]

end FiveGLean.TS24554.MultiHop.Chain
