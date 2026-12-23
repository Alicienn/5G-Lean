/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiTwoPartFields
import FiveGLean.TS38212.RowOrder
import Mathlib.Data.List.Sort

/-!
# TS 38.212 clause 6.3.2.1.2: the priority groups of CSI part 2 for Type II codebooks

Tables 6.3.2.1.2-5A, -5B, -5E, -5F, -5G and -5J split CSI part 2 into group 0 (the wideband
information `X1`), group 1 (the most important half of `X2`) and group 2 (the rest), so that a
PUSCH that is too small can drop group 2 first. `PriorityGroupRows.lean` (generated) compares
the printed rows with these lists.

Proved: the two groups carry every amplitude and phase coefficient and every bitmap bit once.
-/

namespace FiveGLean.TS38212.Csi.Groups

open FiveGLean.TS38212.Csi

/-- The Type II codebook families, one per table: `r16` (-5A and -5J), `r17` port selection
(-5B), `cjt` (-5E), `doppler` (-5F) and `cjtPortSelection` (-5G). -/
inductive Variant where
  | r16 | r17 | cjt | doppler | cjtPortSelection
  deriving DecidableEq, Repr

/-- The sizes that the group split depends on: the rank `v`, `L` beams (`sumL` over the selected
CSI-RS resources), `M` frequency vectors, `K1` port-selection vectors (`sumK1` over the selected
resources), `Q` time-domain vectors and `knz = K^NZ` non-zero coefficients. -/
structure Sizes where
  v : Nat
  L : Nat := 1
  sumL : Nat := 1
  M : Nat := 1
  K1 : Nat := 1
  sumK1 : Nat := 1
  Q : Nat := 1
  knz : Nat

/-- The number of bits of the coefficient bitmap `i₁,₇` over all layers. -/
def bitmapBits (t : Variant) (x : Sizes) : Nat :=
  match t with
  | .r16 => x.v * 2 * x.L * x.M
  | .r17 => x.v * x.K1 * x.M
  | .cjt => x.v * 2 * x.sumL * x.M
  | .doppler => x.v * 2 * x.L * x.M * x.Q
  | .cjtPortSelection => x.v * x.sumK1 * x.M

/-- The PMI indices of TS 38.214 that appear in CSI part 2. -/
inductive Index where
  | i15 | i16 | i17 | i19 | i110 | i23 | i24 | i25
  deriving DecidableEq, Repr

/-- A piece of a group: the group 0 fields, a whole index, or the bits of the `count` highest or
lowest priority coefficients of an index. -/
inductive Part where
  | x1
  | cqiSecondWideband
  | whole (i : Index)
  | high (i : Index) (count bits : Nat)
  | low (i : Index) (count bits : Nat)
  | cqiSecondSubbandEven
  | cqiSecondSubbandOdd
  deriving DecidableEq, Repr

/-- The coefficients of an index in decreasing order of priority: a lower value of the priority
function `pri` (`Pri(l, i, f)` of TS 38.214 clause 5.2.3) is a higher priority. -/
def priorityOrder {α : Type} (pri : α → Nat) (cs : List α) : List α :=
  cs.insertionSort fun a b => pri a ≤ pri b

/-- The coefficients whose bits a piece of a group carries, out of all the coefficients `cs` of
its index, in the order of the bits. -/
def Part.coefficients {α : Type} (pri : α → Nat) (cs : List α) : Part → List α
  | .high _ n _ => (priorityOrder pri cs).take n
  | .low _ n _ => (priorityOrder pri cs).drop (cs.length - n)
  | _ => cs

/-- A `high` piece carries the `n` coefficients of highest priority and a `low` piece the `n` of
lowest priority, in decreasing order of priority. -/
def Part.PriorityRule (p : Part) : Prop :=
  ∀ (α : Type) (pri : α → Nat) (cs : List α),
    match p with
    | .high _ n _ => ∃ rest, (p.coefficients pri cs ++ rest).Perm cs ∧
        (p.coefficients pri cs ++ rest).Pairwise (fun a b => pri a ≤ pri b) ∧
        (p.coefficients pri cs).length = min n cs.length
    | .low _ n _ => ∃ rest, (rest ++ p.coefficients pri cs).Perm cs ∧
        (rest ++ p.coefficients pri cs).Pairwise (fun a b => pri a ≤ pri b) ∧
        (p.coefficients pri cs).length = min n cs.length
    | _ => True

theorem priorityOrder_perm {α : Type} (pri : α → Nat) (cs : List α) :
    (priorityOrder pri cs).Perm cs :=
  List.perm_insertionSort _ _

theorem priorityOrder_sorted {α : Type} (pri : α → Nat) (cs : List α) :
    (priorityOrder pri cs).Pairwise fun a b => pri a ≤ pri b := by
  have : IsTrans α fun a b => pri a ≤ pri b := ⟨fun _ _ _ => Nat.le_trans⟩
  have : Std.Total fun a b => pri a ≤ pri b := ⟨fun _ _ => Nat.le_total _ _⟩
  exact List.pairwise_insertionSort _ _

theorem Part.priorityRule (p : Part) : p.PriorityRule := by
  intro α pri cs
  have hl : (priorityOrder pri cs).length = cs.length := (priorityOrder_perm pri cs).length_eq
  cases p with
  | high i n bits =>
    refine ⟨(priorityOrder pri cs).drop n, ?_, ?_, ?_⟩ <;>
      simp only [Part.coefficients, List.take_append_drop]
    · exact priorityOrder_perm pri cs
    · exact priorityOrder_sorted pri cs
    · rw [List.length_take, hl]
  | low i n bits =>
    refine ⟨(priorityOrder pri cs).take (cs.length - n), ?_, ?_, ?_⟩ <;>
      simp only [Part.coefficients, List.take_append_drop]
    · exact priorityOrder_perm pri cs
    · exact priorityOrder_sorted pri cs
    · rw [List.length_drop, hl]
      omega
  | _ => trivial

/-- Amplitude and phase coefficients of group 1, `max(0, ⌈K^NZ/2⌉ - v)`. -/
def firstCount (x : Sizes) : Nat := (x.knz + 1) / 2 - x.v

/-- Amplitude and phase coefficients of group 2, `min(K^NZ - v, ⌊K^NZ/2⌋)`. -/
def secondCount (x : Sizes) : Nat := min (x.knz - x.v) (x.knz / 2)

/-- The indices sent whole, ahead of the coefficients of group 1. -/
def leading : Variant → List Index
  | .r16 => [.i23, .i15, .i16]
  | .r17 => [.i23]
  | .cjt => [.i23, .i15, .i16, .i19]
  | .doppler => [.i23, .i15, .i16, .i110]
  | .cjtPortSelection => [.i23]

/-- Group 0. -/
def group0 (t : Variant) : List Part :=
  if t = .doppler then [.x1, .cqiSecondWideband] else [.x1]

/-- Group 1. In the CJT port selection table `i₁,₉` follows the phases. -/
def group1 (t : Variant) (x : Sizes) : List Part :=
  (leading t).map .whole
    ++ [.high .i24 (firstCount x) 3, .high .i25 (firstCount x) 4]
    ++ (if t = .cjtPortSelection then [.whole .i19] else [])
    ++ [.high .i17 (bitmapBits t x - x.knz / 2) 1]
    ++ (if t = .doppler then [.cqiSecondSubbandEven] else [])

/-- Group 2. -/
def group2 (t : Variant) (x : Sizes) : List Part :=
  [.low .i24 (secondCount x) 3, .low .i25 (secondCount x) 4, .low .i17 (x.knz / 2) 1]
    ++ (if t = .doppler then [.cqiSecondSubbandOdd] else [])

/-- The two groups together carry one amplitude and one phase per non-zero coefficient, except the
strongest coefficient of each layer. -/
theorem counts_add (x : Sizes) (h : x.v ≤ x.knz) :
    firstCount x + secondCount x = x.knz - x.v := by
  unfold firstCount secondCount
  omega

/-- The two groups together carry the whole bitmap. -/
theorem bitmap_add (t : Variant) (x : Sizes) (h : x.knz / 2 ≤ bitmapBits t x) :
    bitmapBits t x - x.knz / 2 + x.knz / 2 = bitmapBits t x :=
  Nat.sub_add_cancel h

/-! ## Reports configured with `valueOfM` (table -5J) -/

/-- The CRIs of table -5J, in print order. -/
def cris : List TwoPart.Owner :=
  [.nonReported .first, .nonReported .last, .reported .first, .reported .last]

/-- The rows of table -5J: group 0 of every CRI, then groups 1 and 2 CRI by CRI. -/
def multiRows : List (TwoPart.Owner × Nat) :=
  cris.map (·, 0) ++ cris.flatMap fun c => [(c, 1), (c, 2)]

end FiveGLean.TS38212.Csi.Groups
