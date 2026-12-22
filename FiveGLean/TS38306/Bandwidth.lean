/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Maximum transmission bandwidth configurations (TS 38.101-1 and 38.101-2, clause 5.3.2)

The data rate formula of TS 38.306 clause 4.1.2 takes `N_PRB^{BW,μ}`, the maximum number of
resource blocks for a UE channel bandwidth and a numerology, from Table 5.3.2-1 of TS 38.101-1
(FR1, version 19.7.0) and of TS 38.101-2 (FR2, version 19.5.0). Both tables were read from the
locked documents. `none` is an entry marked `N/A`, or a bandwidth that the table does not list.
-/

namespace FiveGLean.TS38306

/-- Frequency range of a carrier. -/
inductive FR where
  /-- FR1 (below 7.125 GHz). -/
  | fr1
  /-- FR2 (FR2-1 and FR2-2). -/
  | fr2
  deriving DecidableEq, Repr

/-- One cell of Table 5.3.2-1: frequency range, numerology `μ` (SCS `15·2^μ` kHz), channel
bandwidth in MHz and `N_RB`. -/
structure BwRow where
  /-- Frequency range of the table. -/
  fr : FR
  /-- Numerology `μ`. -/
  mu : Nat
  /-- UE channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- Maximum transmission bandwidth configuration `N_RB`. -/
  nRb : Nat
  deriving DecidableEq, Repr

/-- The rows of one subcarrier spacing. -/
def bwRows (fr : FR) (mu : Nat) (l : List (Nat × Nat)) : List BwRow :=
  l.map fun (bw, n) => ⟨fr, mu, bw, n⟩

/-- TS 38.101-1 Table 5.3.2-1 (FR1). -/
def bwTableFr1 : List BwRow :=
  bwRows .fr1 0 [(3, 15), (5, 25), (7, 35), (10, 52), (15, 79), (20, 106), (25, 133), (30, 160),
    (35, 188), (40, 216), (45, 242), (50, 270)] ++
  bwRows .fr1 1 [(5, 11), (10, 24), (15, 38), (20, 51), (25, 65), (30, 78), (35, 92), (40, 106),
    (45, 119), (50, 133), (60, 162), (70, 189), (80, 217), (90, 245), (100, 273)] ++
  bwRows .fr1 2 [(10, 11), (15, 18), (20, 24), (25, 31), (30, 38), (35, 44), (40, 51), (45, 58),
    (50, 65), (60, 79), (70, 93), (80, 107), (90, 121), (100, 135)]

/-- TS 38.101-2 Table 5.3.2-1 (FR2). -/
def bwTableFr2 : List BwRow :=
  bwRows .fr2 2 [(50, 66), (100, 132), (200, 264)] ++
  bwRows .fr2 3 [(50, 32), (100, 66), (200, 132), (400, 264)] ++
  bwRows .fr2 5 [(400, 66), (800, 124), (1600, 248)] ++
  bwRows .fr2 6 [(400, 33), (800, 62), (1600, 124), (2000, 148)]

/-- Both tables. -/
def bwTable : List BwRow := bwTableFr1 ++ bwTableFr2

/-- `N_PRB^{BW,μ}`: the maximum number of resource blocks for a channel bandwidth. -/
def nRbMax (fr : FR) (mu bwMHz : Nat) : Option Nat :=
  (bwTable.find? fun r => r.fr == fr && r.mu == mu && r.bwMHz == bwMHz).map (·.nRb)

/-- Every entry of the two tables fits in its channel: the `N_RB` resource blocks of 12
subcarriers occupy at most the channel bandwidth. -/
theorem bwTable_fits : ∀ r ∈ bwTable, 12 * r.nRb * (15 * 2 ^ r.mu) ≤ r.bwMHz * 1000 := by decide

/-- The largest resource block allocation of the two tables is 273 (FR1, 30 kHz, 100 MHz). -/
theorem bwTable_le_273 : ∀ r ∈ bwTable, r.nRb ≤ 273 := by decide

/-- A looked-up allocation is at most 273 resource blocks. -/
theorem nRbMax_le {fr mu bw n} (h : nRbMax fr mu bw = some n) : n ≤ 273 := by
  unfold nRbMax at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact bwTable_le_273 r (List.mem_of_find?_eq_some hr)

#guard nRbMax .fr1 1 100 == some 273
#guard nRbMax .fr1 0 100 == none
#guard nRbMax .fr2 3 400 == some 264

end FiveGLean.TS38306
