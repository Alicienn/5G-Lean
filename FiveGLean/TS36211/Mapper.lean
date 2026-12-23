/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 36.211: the mapping of symbols to resource elements

Every LTE channel maps a sequence of symbols to a list of resource elements in a fixed order. An
element can be sent, skipped (not part of the mapping: it consumes no symbol) or counted but not
transmitted (it consumes a symbol that is lost). This module is the common core; the channel
modules say which elements are which.
-/

namespace FiveGLean.TS36211.Mapper

/-- What happens to a resource element in the mapping. -/
inductive Status
  | sent
  | counted
  | skipped
  deriving DecidableEq, Repr

/-- Assigns symbols to resource elements in order; returns the transmitted pairs. -/
def mapSymbols {ρ α : Type} (status : ρ → Status) : List ρ → List α → List (ρ × α)
  | [], _ => []
  | _ :: _, [] => []
  | r :: rs, a :: as =>
    match status r with
    | .sent => (r, a) :: mapSymbols status rs as
    | .counted => mapSymbols status rs as
    | .skipped => mapSymbols status rs (a :: as)

/-- Number of symbols a list of elements consumes. -/
def consumed {ρ : Type} (status : ρ → Status) (rs : List ρ) : Nat :=
  (rs.filter fun r => status r != .skipped).length

/-- Only elements marked `sent` carry a symbol. -/
theorem mapSymbols_sent {ρ α : Type} (status : ρ → Status) (rs : List ρ) (as : List α) :
    ∀ p ∈ mapSymbols status rs as, status p.1 = .sent := by
  induction rs generalizing as with
  | nil => simp [mapSymbols]
  | cons r rs ih =>
    cases as with
    | nil => simp [mapSymbols]
    | cons a as =>
      intro p hp
      simp only [mapSymbols] at hp
      split at hp
      · rename_i h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h
        · exact ih as p hp
      · exact ih as p hp
      · exact ih (a :: as) p hp

/-- Skipped elements do not move the position in the symbol sequence: dropping them from the
list gives the same transmission. -/
theorem mapSymbols_filter_skipped {ρ α : Type} (status : ρ → Status) (rs : List ρ)
    (as : List α) :
    mapSymbols status (rs.filter fun r => status r != .skipped) as = mapSymbols status rs as := by
  induction rs generalizing as with
  | nil => rfl
  | cons r rs ih =>
    cases as with
    | nil =>
      cases h : status r <;> simp [h, mapSymbols] <;>
        cases rs.filter (fun r => status r != .skipped) <;> rfl
    | cons a as =>
      cases h : status r <;> simp [h, mapSymbols, ih]

/-- Turning an element from sent into counted only removes transmissions, it never moves a
symbol to another element. -/
theorem mapSymbols_counted_subset {ρ α : Type} (status status' : ρ → Status) (rs : List ρ)
    (as : List α)
    (h : ∀ r, status' r = status r ∨ (status r = .sent ∧ status' r = .counted)) :
    ∀ p ∈ mapSymbols status' rs as, p ∈ mapSymbols status rs as := by
  induction rs generalizing as with
  | nil => simp [mapSymbols]
  | cons r rs ih =>
    cases as with
    | nil => simp [mapSymbols]
    | cons a as =>
      intro p hp
      rcases h r with he | ⟨hs, hc⟩
      · simp only [mapSymbols, he] at hp ⊢
        split at hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih as p hp)
        · exact ih as p hp
        · exact ih (a :: as) p hp
      · simp only [mapSymbols, hs, hc] at hp ⊢
        exact List.mem_cons_of_mem _ (ih as p hp)

/-- Elements in increasing order of first the subcarrier `k`, then the symbol `l`. -/
def kThenL (ks ls : List Nat) : List (Nat × Nat) := ls.flatMap fun l => ks.map fun k => (k, l)

theorem kThenL_length (ks ls : List Nat) : (kThenL ks ls).length = ls.length * ks.length := by
  induction ls with
  | nil => simp [kThenL]
  | cons l ls ih =>
    simp only [kThenL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

end FiveGLean.TS36211.Mapper
