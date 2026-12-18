/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 38.321: helpers shared by the later procedures (clauses 5.18 and following)

A finite index type (`Fin n`) for timers that exist per instance (per logical channel and
direction, per QoS flow), and a small association list of activated items per cell, used by the
activation rules that are reset on reconfiguration.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- `Fin n` as a timer index. -/
instance enumFin (n : Nat) : Enum (Fin n) where
  all := List.finRange n
  complete t := List.mem_finRange t
  nodup := List.nodup_finRange n


/-! ## Activated items per cell -/

/-- Activated items (resource sets, TCI states) per cell. -/
abbrev ActSets := List (Nat × List Nat)

namespace ActSets

/-- The activated items of a cell. -/
def get (s : ActSets) (c : Nat) : List Nat := (s.lookup c).getD []

/-- Replace the activated items of a cell. -/
def put (s : ActSets) (c : Nat) (l : List Nat) : ActSets := (c, l) :: s.filter (fun e => e.1 != c)

/-- Deactivate every item of a cell. -/
def clearCell (s : ActSets) (c : Nat) : ActSets := s.put c []

/-- Activate an item of a cell. -/
def activate (s : ActSets) (c i : Nat) : ActSets :=
  if i ∈ s.get c then s else s.put c (s.get c ++ [i])

/-- Deactivate an item of a cell. -/
def deactivate (s : ActSets) (c i : Nat) : ActSets := s.put c ((s.get c).filter (· != i))

theorem get_put (s : ActSets) (c : Nat) (l : List Nat) : (s.put c l).get c = l := by
  simp [get, put]

theorem get_clearCell (s : ActSets) (c : Nat) : (s.clearCell c).get c = [] := get_put s c []

theorem lookup_filter_ne (s : ActSets) (c c' : Nat) (h : c' ≠ c) :
    (s.filter (fun e => e.1 != c)).lookup c' = s.lookup c' := by
  induction s with
  | nil => rfl
  | cons e t ih =>
    by_cases he : e.1 = c
    · have h1 : (c' == c) = false := by simp; omega
      simp [List.filter, he, h1, List.lookup, ih]
    · have h2 : (e.1 != c) = true := by simpa using he
      simp [List.filter, h2, List.lookup, ih]

theorem get_put_ne (s : ActSets) (c c' : Nat) (l : List Nat) (h : c' ≠ c) :
    (s.put c l).get c' = s.get c' := by
  have h1 : (c' == c) = false := by simp; omega
  simp [get, put, List.lookup, h1, lookup_filter_ne s c c' h]

end ActSets

end FiveGLean.TS38321
