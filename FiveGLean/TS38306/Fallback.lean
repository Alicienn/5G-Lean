/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Fallback band combinations and cell group partitions

A UE that reports a band combination also supports its fallbacks, even though they are not
signalled. A fallback is obtained by removing bands or reducing the number of carriers of a band.
-/

namespace FiveGLean.TS38306

/-- One band entry of a band combination. -/
structure BandEntry where
  /-- Band number. -/
  band : Nat
  /-- Number of carriers in the band. -/
  ccs : Nat
  deriving DecidableEq, Repr

/-- `Fallback f c`: `f` is obtained from `c` by removing entries and lowering carrier numbers. -/
inductive Fallback : List BandEntry → List BandEntry → Prop where
  /-- The empty combination falls back from the empty one. -/
  | nil : Fallback [] []
  /-- A band is removed. -/
  | drop {f c e} : Fallback f c → Fallback f (e :: c)
  /-- A band is kept with at most as many carriers. -/
  | keep {f c b n m} : n ≤ m → Fallback f c → Fallback (⟨b, n⟩ :: f) (⟨b, m⟩ :: c)

/-- Every combination is its own fallback. -/
theorem Fallback.refl : ∀ c, Fallback c c
  | [] => .nil
  | _ :: c => .keep (Nat.le_refl _) (Fallback.refl c)

/-- A fallback of a fallback is a fallback. -/
theorem Fallback.trans {a b c : List BandEntry} (h₁ : Fallback a b) (h₂ : Fallback b c) :
    Fallback a c := by
  induction h₂ generalizing a with
  | nil => exact h₁
  | drop _ ih => exact .drop (ih h₁)
  | keep hnm _ ih =>
    cases h₁ with
    | drop h => exact .drop (ih h)
    | keep hkn h => exact .keep (Nat.le_trans hkn hnm) (ih h)

/-- The UE supports `c` when `c` is a fallback of a reported band combination. -/
@[req "REQ-38306-4.2.7.11-008" "REQ-38306-4.2.16.1.5-001" "REQ-38306-4.2.16.1.5-002"]
def Supports (reported : List (List BandEntry)) (c : List BandEntry) : Prop :=
  ∃ r ∈ reported, Fallback c r

/-- Reported combinations are supported. -/
theorem Supports.of_mem {reported : List (List BandEntry)} {c} (h : c ∈ reported) :
    Supports reported c := ⟨c, h, Fallback.refl c⟩

/-- The fallbacks of a supported combination are supported, so a fallback per band or per carrier
feature set does not need to be signalled. -/
@[req "REQ-38306-4.2.7.11-003" "REQ-38306-4.2.7.11-010" "REQ-38306-4.2.7.5-009"
  "REQ-38306-4.2.7.7-004"]
theorem Supports.fallback {reported : List (List BandEntry)} {c f}
    (h : Supports reported c) (hf : Fallback f c) : Supports reported f := by
  obtain ⟨r, hr, hcr⟩ := h
  exact ⟨r, hr, hf.trans hcr⟩

/-! ## Carriers of NR-DC cell groups (clause 4.2.7.12) -/

/-- A carrier of a band combination, with the index of its band entry. -/
structure GroupedCarrier where
  /-- Index of the band entry. -/
  entry : Nat
  /-- Whether the carrier is in the SCG (otherwise in the MCG). -/
  scg : Bool
  deriving DecidableEq, Repr

/-- With two or more band entries, the carriers of one entry are all in the same cell group; with
a single entry of more than two carriers, any split is supported. -/
@[req "REQ-38306-4.2.7.12-001" "REQ-38306-4.2.7.12-002"]
def CellGroupSplitOk (entries : Nat) (carriers : List GroupedCarrier) : Prop :=
  2 ≤ entries → ∀ a ∈ carriers, ∀ b ∈ carriers, a.entry = b.entry → a.scg = b.scg

/-- With a single band entry every split is allowed. -/
theorem cellGroupSplitOk_single (carriers : List GroupedCarrier) : CellGroupSplitOk 1 carriers :=
  fun h => absurd h (by omega)

/-- Releasing band 1 of a reported combination gives a supported one. -/
example : Supports [[⟨1, 2⟩, ⟨78, 1⟩]] [⟨78, 1⟩] :=
  ⟨_, List.mem_singleton_self _, .drop (Fallback.refl _)⟩

end FiveGLean.TS38306
