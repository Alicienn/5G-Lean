/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Node

/-!
# Connection tables and message-history predicates
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-- Every local AP ID in the table is below the counter that allocates them. -/
def Fresh (tbl : List Conn) (n : Nat) : Prop := ∀ c ∈ tbl, ∀ l, c.loc = some l → l < n

theorem consistent_sublist {tbl l : List Conn} (h : Consistent tbl) (hs : l.Sublist tbl) :
    Consistent l := fun c hc c' hc' hi he =>
  h c (hs.subset hc) c' (hs.subset hc') hi he

theorem fresh_sublist {tbl l : List Conn} {n : Nat} (h : Fresh tbl n) (hs : l.Sublist tbl) :
    Fresh l n := fun c hc => h c (hs.subset hc)

theorem fresh_mono {tbl : List Conn} {n m : Nat} (h : Fresh tbl n) (hnm : n ≤ m) : Fresh tbl m :=
  fun c hc l hl => Nat.lt_of_lt_of_le (h c hc l hl) hnm

/-- Adding a connection with a fresh local ID keeps the table consistent. -/
theorem consistent_append {tbl : List Conn} {n : Nat} (h : Consistent tbl) (hf : Fresh tbl n)
    (rem : Option Nat) : Consistent (tbl ++ [⟨some n, rem⟩]) := by
  intro c hc c' hc' hs he
  simp only [List.mem_append, List.mem_singleton] at hc hc'
  rcases hc with hc | rfl <;> rcases hc' with hc' | rfl
  · exact h c hc c' hc' hs he
  · exfalso
    have := hf c hc n (by simpa using he)
    omega
  · exfalso
    have := hf c' hc' n (by simpa using he.symm)
    omega
  · rfl

theorem fresh_append {tbl : List Conn} {n : Nat} (hf : Fresh tbl n) (rem : Option Nat) :
    Fresh (tbl ++ [⟨some n, rem⟩]) (n + 1) := by
  intro c hc l hl
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · have := hf c hc l hl; omega
  · simp at hl; omega

theorem fillRem_loc (rn a : Nat) (c : Conn) : (fillRem rn a c).loc = c.loc := by
  unfold fillRem; split <;> rfl

theorem consistent_map_fill {tbl : List Conn} (h : Consistent tbl) (rn a : Nat) :
    Consistent (tbl.map (fillRem rn a)) := by
  intro c hc c' hc' hs he
  simp only [List.mem_map] at hc hc'
  obtain ⟨d, hd, rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hc'
  rw [fillRem_loc] at hs he
  rw [fillRem_loc] at he
  have := h d hd d' hd' hs he
  rw [this]

theorem fresh_map_fill {tbl : List Conn} {n : Nat} (h : Fresh tbl n) (rn a : Nat) :
    Fresh (tbl.map (fillRem rn a)) n := by
  intro c hc l hl
  simp only [List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  rw [fillRem_loc] at hl
  exact h d hd l hl

/-! ## "A message followed later by another" -/

/-- The list holds a message satisfying `P` followed (later in the list) by one satisfying `Q`. -/
def RelAfter (P Q : NgMsg → Prop) : List NgMsg → Prop
  | [] => False
  | x :: xs => (P x ∧ ∃ y ∈ xs, Q y) ∨ RelAfter P Q xs

theorem relAfter_append_left {P Q : NgMsg → Prop} {l : List NgMsg} (h : RelAfter P Q l)
    (l' : List NgMsg) : RelAfter P Q (l ++ l') := by
  induction l with
  | nil => exact h.elim
  | cons x xs ih =>
    rcases h with ⟨hp, y, hy, hq⟩ | h
    · exact Or.inl ⟨hp, y, List.mem_append_left _ hy, hq⟩
    · exact Or.inr (ih h)

theorem relAfter_of {P Q : NgMsg → Prop} {l l' : List NgMsg} (hP : ∃ x ∈ l, P x)
    (hQ : ∃ y ∈ l', Q y) : RelAfter P Q (l ++ l') := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := hP; simp at hx
  | cons x xs ih =>
    obtain ⟨z, hz, hpz⟩ := hP
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨y, hy, hq⟩ := hQ
      exact Or.inl ⟨hpz, y, List.mem_append_right _ hy, hq⟩
    · exact Or.inr (ih ⟨z, hz, hpz⟩)

end FiveGLean.TS38413.Composition
