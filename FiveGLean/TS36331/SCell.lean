/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.10.3a and 5.3.10.3b: SCell release, addition and
modification

The secondary cells of LTE carrier aggregation. A cell is identified by its
`sCellIndex`; its radio configuration is abstract. SCell groups and the PSCell
are in
`SCellGroup.lean`.
-/

namespace FiveGLean.TS36331.SCell

/-- The state that lower layers are told to keep an SCell in (`sCellState`). -/
inductive Activation where
  | activated
  | dormant
  | deactivated
  deriving Repr, DecidableEq

structure SCell where
  index : Nat
  config : Nat
  state : Activation
  deriving Repr, DecidableEq

/-- `sCellToReleaseList` (clause 5.3.10.3a). -/
@[req "REQ-36331-5.3.10.3-090"]
def release (cells : List SCell) (indices : List Nat) : List SCell :=
  cells.filter fun c => !indices.contains c.index

/-- One entry of `sCellToAddModList`. -/
structure AddMod where
  index : Nat
  config : Nat
  state : Option Activation := none
  deriving Repr, DecidableEq

/-- Addition or modification of one SCell (clause 5.3.10.3b). A new SCell is
deactivated unless `sCellState` says otherwise; a modified one keeps its state
unless `sCellState` is present. -/
def addMod (cells : List SCell) (a : AddMod) : List SCell :=
  match cells.find? fun c => c.index == a.index with
  | none => cells ++ [⟨a.index, a.config, a.state.getD .deactivated⟩]
  | some old =>
    cells.map fun c =>
      if c.index == a.index then ⟨a.index, a.config, a.state.getD old.state⟩ else c

/-- Release first, then addition and modification. -/
def reconfigure (cells : List SCell) (toRelease : List Nat) (toAddMod : List AddMod) :
    List SCell :=
  toAddMod.foldl addMod (release cells toRelease)

/-- No released SCell is left. -/
theorem release_removes (cells : List SCell) (ind : List Nat) :
    ∀ c ∈ release cells ind, c.index ∉ ind := by
  intro c h
  simpa [release] using (List.mem_filter.mp h).2

/-- After an addition or modification the SCell is configured as received. -/
theorem addMod_configured (cells : List SCell) (a : AddMod) :
    ∃ c ∈ addMod cells a, c.index = a.index ∧ c.config = a.config := by
  unfold addMod
  split
  · exact ⟨⟨a.index, a.config, a.state.getD .deactivated⟩, by simp, rfl, rfl⟩
  · next old h =>
    have hm := List.mem_of_find?_eq_some h
    have hi : (old.index == a.index) = true := List.find?_some (p := fun c : SCell => c.index == a.index) h
    refine ⟨⟨a.index, a.config, a.state.getD old.state⟩, ?_, rfl, rfl⟩
    exact List.mem_map.mpr ⟨old, hm, by simp [hi]⟩

example : reconfigure [⟨1, 0, .activated⟩, ⟨2, 0, .dormant⟩] [1] [⟨2, 7, none⟩, ⟨3, 1, none⟩] =
    [⟨2, 7, .dormant⟩, ⟨3, 1, .deactivated⟩] := by decide

end FiveGLean.TS36331.SCell
