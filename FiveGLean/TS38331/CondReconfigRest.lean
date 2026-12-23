/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.5.13.3, 5.3.5.13.4 and 5.3.5.13.8: conditional
reconfiguration entries, the measurement configuration a condition refers to,
and the execution of a subsequent conditional PSCell addition or change
-/

namespace FiveGLean.TS38331.CondReconfigRest

open FiveGLean.Spec

structure Entry where
  id : Nat
  securityCellSet : Option Nat := none
  reconfiguration : Option Nat := none
  deriving Repr, DecidableEq

/-- Fields present in the received entry replace the stored ones. -/
def merge (stored received : Entry) : Entry :=
  { id := stored.id
    securityCellSet := received.securityCellSet.or stored.securityCellSet
    reconfiguration := received.reconfiguration.or stored.reconfiguration }

@[req "REQ-38331-5.3.5.13.3-006" "REQ-38331-5.3.5.13.3-007" "REQ-38331-5.3.5.13.3-008"]
def addMod (stored : List Entry) (e : Entry) : List Entry :=
  if stored.any (·.id == e.id) then
    stored.map fun x => if x.id == e.id then merge x e else x
  else stored ++ [e]

theorem addMod_keeps_entry (stored : List Entry) (e : Entry) :
    (addMod stored e).any (·.id == e.id) = true := by
  unfold addMod
  split
  · next h =>
    obtain ⟨x, hx, k⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨merge x e, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨x, hx, by simp [k]⟩
    · simpa [merge] using k
  · simp

structure Processed where
  entries : List Entry
  evaluate : Bool
  deriving Repr, DecidableEq

/-- Processing a received list stores each entry, then evaluates the
execution conditions. -/
@[req "REQ-38331-5.3.5.13.3-009"]
def processAddModList (stored received : List Entry) : Processed :=
  { entries := received.foldl addMod stored, evaluate := true }

private theorem addMod_keeps_other (stored : List Entry) (e : Entry) (i : Nat)
    (h : stored.any (·.id == i) = true) : (addMod stored e).any (·.id == i) = true := by
  obtain ⟨x, hx, k⟩ := List.any_eq_true.mp h
  unfold addMod
  split
  · refine List.any_eq_true.mpr ?_
    by_cases c : (x.id == e.id) = true
    · exact ⟨merge x e, List.mem_map.mpr ⟨x, hx, by simp [c]⟩, by simpa [merge] using k⟩
    · exact ⟨x, List.mem_map.mpr ⟨x, hx, by simp [c]⟩, k⟩
  · exact List.any_eq_true.mpr ⟨x, List.mem_append_left _ hx, k⟩

private theorem foldl_keeps (received stored : List Entry) (i : Nat)
    (h : stored.any (·.id == i) = true) :
    (received.foldl addMod stored).any (·.id == i) = true := by
  induction received generalizing stored with
  | nil => exact h
  | cons e es ih => exact ih (addMod stored e) (addMod_keeps_other stored e i h)

/-- Every received identity is stored after processing the whole list. -/
theorem every_received_entry_stored (stored received : List Entry) :
    ∀ e ∈ received, (processAddModList stored received).entries.any (·.id == e.id) = true := by
  intro e he
  simp only [processAddModList]
  induction received generalizing stored with
  | nil => simp at he
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | h
    · exact foldl_keeps fs _ _ (addMod_keeps_entry stored e)
    · exact ih _ h

inductive Group where
  | mcg
  | scg
  deriving Repr, DecidableEq

inductive Condition where
  | scg
  | pscell
  /-- `condExecutionCond`, configured on the SCG side or not. -/
  | plain (viaScgSide : Bool)
  deriving Repr, DecidableEq

/-- The measurement configuration a condition's `measId` belongs to. -/
@[req "REQ-38331-5.3.5.13.4-011" "REQ-38331-5.3.5.13.4-012" "REQ-38331-5.3.5.13.4-013"
  "REQ-38331-5.3.5.13.4-014"]
def measConfig : Condition → Group
  | .scg => .scg
  | .pscell => .mcg
  | .plain viaScgSide => if viaScgSide then .scg else .mcg

@[req "REQ-38331-5.3.5.13.4-015"]
def considered (plain scg : List Nat) (subsequent : Bool) : List Nat :=
  if !plain.isEmpty && !scg.isEmpty && subsequent then scg else plain ++ scg

@[req "REQ-38331-5.3.5.13.4-016"]
def fulfilled (entryConditionMet metForTimeToTrigger : Bool) (timeBased : Bool) : Bool :=
  if timeBased then entryConditionMet else metForTimeToTrigger

structure Execution where
  applied : Nat
  releasedBearers : List Nat
  deriving Repr, DecidableEq

/-- Bearers absent from the subsequent candidate configuration are
released. -/
@[req "REQ-38331-5.3.5.13.8-096" "REQ-38331-5.3.5.13.8-097"]
def execute (stored : Nat) (current candidate : List Nat) : Execution :=
  { applied := stored, releasedBearers := current.filter (!candidate.contains ·) }

theorem kept_bearers_not_released (s : Nat) (cur cand : List Nat) :
    ∀ b ∈ cand, b ∉ (execute s cur cand).releasedBearers := by
  intro b hb h
  simp [execute, hb] at h

/-! ## Examples -/

#guard considered [1] [2] true = [2]
#guard (execute 7 [1, 2] [2]).releasedBearers = [1]

end FiveGLean.TS38331.CondReconfigRest
