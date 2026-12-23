/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Choreography

/-!
# Exploration that visits each state once

`Explore.check` walks every path, so its cost grows with the number of interleavings. `Memo.check`
keeps the states already proved correct and does not explore them again, so its cost grows with the
number of distinct states.

Each stored state carries its proof (`Good`), so the soundness of the search does not depend on the
table that stores them: `key` only chooses the bucket of a state, and a stored state is reused only
when it is equal to the one looked for.
-/

namespace FiveGLean.E2E.Memo

open FiveGLean.E2E.Explore

variable {S : Type} (succ : S → List (Option S)) (safe goal : S → Bool)

/-- Every run from `s` is safe, meets no error, ends in the goal and takes fewer than `n` steps. -/
def Good : Nat → S → Prop
  | 0, _ => False
  | n + 1, s => safe s = true ∧ (succ s = [] → goal s = true) ∧ none ∉ succ s ∧
      ∀ t, some t ∈ succ s → Good n t

variable {succ safe goal} in
theorem Good.mono {n m : Nat} {s : S} (h : Good succ safe goal n s) (hm : n ≤ m) :
    Good succ safe goal m s := by
  induction n generalizing m s with
  | zero => exact h.elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact ⟨h.1, h.2.1, h.2.2.1, fun t ht => ih (h.2.2.2 t ht) (by omega)⟩

/-- A state already proved, with its bound. -/
structure Entry where
  state : S
  height : Nat
  ok : Good succ safe goal height state

/-- A search tree of buckets. -/
inductive Table where
  | leaf
  | node (left : Table) (key : Nat) (bucket : List (Entry succ safe goal)) (right : Table)

variable {succ safe goal} [DecidableEq S]

def Table.find (k : Nat) (s : S) : Table succ safe goal → Option { n // Good succ safe goal n s }
  | .leaf => none
  | .node l k' b r =>
    if k = k' then
      b.findSome? fun e => if h : e.state = s then some ⟨e.height, h ▸ e.ok⟩ else none
    else if k < k' then l.find k s else r.find k s

def Table.insert (k : Nat) (e : Entry succ safe goal) : Table succ safe goal →
    Table succ safe goal
  | .leaf => .node .leaf k [e] .leaf
  | .node l k' b r =>
    if k = k' then .node l k' (e :: b) r
    else if k < k' then .node (l.insert k e) k' b r else .node l k' b (r.insert k e)

/-- Prove every successor in the list, threading the table. -/
def children
    (visit : (s : S) → Table succ safe goal →
      Option ({ n // Good succ safe goal n s } × Table succ safe goal)) :
    (l : List (Option S)) → Table succ safe goal →
      Option ({ n // none ∉ l ∧ ∀ t, some t ∈ l → Good succ safe goal n t } ×
        Table succ safe goal)
  | [], tb => some (⟨0, by simp⟩, tb)
  | none :: _, _ => none
  | some x :: rest, tb =>
    match visit x tb with
    | none => none
    | some (⟨m, hm⟩, tb1) =>
      match children visit rest tb1 with
      | none => none
      | some (⟨n, hn⟩, tb2) =>
        some (⟨max m n, by
          refine ⟨by simpa using hn.1, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with h | h
          · cases h
            exact hm.mono (by omega)
          · exact (hn.2 t h).mono (by omega)⟩, tb2)

/-- Depth-first search, at most `fuel - 1` transitions deep. -/
def visit (key : S → Nat) : Nat → (s : S) → Table succ safe goal →
    Option ({ n // Good succ safe goal n s } × Table succ safe goal)
  | 0, _, _ => none
  | fuel + 1, s, tb =>
    match tb.find (key s) s with
    | some p => some (p, tb)
    | none =>
      if hs : safe s = true then
        if hg : (!(succ s).isEmpty || goal s) = true then
          match children (visit key fuel) (succ s) tb with
          | none => none
          | some (⟨n, hn⟩, tb1) =>
            have ok : Good succ safe goal (n + 1) s :=
              ⟨hs, fun h => by simpa [h] using hg, hn.1, hn.2⟩
            some (⟨n + 1, ok⟩, tb1.insert (key s) ⟨s, n + 1, ok⟩)
        else none
      else none

variable (succ safe goal)

/-- Every run from `s` is correct and takes fewer than `fuel` transitions. -/
def check (key : S → Nat) (fuel : Nat) (s : S) : Bool :=
  match visit (succ := succ) (safe := safe) (goal := goal) key fuel s .leaf with
  | some (⟨n, _⟩, _) => decide (n ≤ fuel)
  | none => false

variable {succ safe goal}

omit [DecidableEq S] in
theorem Good.steps {s t : S} {k n : Nat} (h : Good succ safe goal n s)
    (hr : Steps succ s k t) : ∃ m, k + m ≤ n ∧ Good succ safe goal m t := by
  induction hr generalizing n with
  | refl s => exact ⟨n, by omega, h⟩
  | head hst _ ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
      obtain ⟨j, hj, g⟩ := ih (h.2.2.2 _ hst)
      exact ⟨j, by omega, g⟩

/-- What a successful search says about every state reachable from `s`; same conclusion as
`Explore.check_sound`. -/
theorem check_sound {key : S → Nat} {fuel k : Nat} {s t : S}
    (h : check succ safe goal key fuel s = true) (hr : Steps succ s k t) :
    safe t = true ∧ none ∉ succ t ∧ (succ t = [] → goal t = true) ∧ k < fuel := by
  unfold check at h
  split at h
  next n g tb _ =>
    obtain ⟨m, hm, gt⟩ := Good.steps g hr
    have hn : n ≤ fuel := of_decide_eq_true h
    cases m with
    | zero => exact gt.elim
    | succ m => exact ⟨gt.1, gt.2.2.1, gt.2.1, by omega⟩
  next => cases h

end FiveGLean.E2E.Memo
