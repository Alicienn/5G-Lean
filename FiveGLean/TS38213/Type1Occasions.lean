/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 9.1.2.1: assigning PDSCH rows to occasions

The pseudocode that, for one DL slot, repeatedly takes the smallest last symbol `m` of the
remaining rows and puts every row that starts by `m` into the next occasion. The rows of one
occasion all contain symbol `m`, so they overlap and the UE receives at most one of them.
-/

namespace FiveGLean.TS38213.Type1Occ

open FiveGLean.TS38213 FiveGLean.TS38213.HarqAck

/-- A row of the time domain allocation table: its index and SLIV. -/
structure Row where
  index : Nat
  sliv : Sliv
  deriving Repr, DecidableEq

/-- Last symbol of a row (the SLIV length is at least one). -/
def Row.last (r : Row) : Nat := r.sliv.start + r.sliv.len - 1

/-- `m`: the smallest last OFDM symbol index among the rows. -/
@[req "REQ-38213-9.1.2.1-191"]
def smallestLast (r : Row) (rs : List Row) : Nat := rs.foldl (fun a x => min a x.last) r.last

theorem smallestLast_le (r : Row) (rs : List Row) : ∀ x ∈ r :: rs, smallestLast r rs ≤ x.last := by
  have h : ∀ (l : List Row) (a : Nat),
      (l.foldl (fun a x => min a x.last) a ≤ a) ∧
        ∀ x ∈ l, l.foldl (fun a x => min a x.last) a ≤ x.last := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons y t ih =>
      intro a
      refine ⟨Nat.le_trans (ih _).1 (Nat.min_le_left _ _), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans (ih _).1 (Nat.min_le_right _ _)
      · exact (ih _).2 x hx
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact (h rs x.last).1
  · exact (h rs r.last).2 x hx

/-- The loop `while R ≠ ∅`: every row starting by `m` gets occasion `j`, leaves `R`, and `j`
grows. The result lists `(row index, occasion)`; `fuel` bounds the rounds. -/
@[req "REQ-38213-9.1.2.1-121" "REQ-38213-9.1.2.1-124" "REQ-38213-9.1.2.1-125"
  "REQ-38213-9.1.2.1-133"]
def assign : Nat → Nat → List Row → List (Nat × Nat)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, j, r :: rs =>
    let m := smallestLast r rs
    let now := (r :: rs).filter fun x => x.sliv.start ≤ m
    let rest := (r :: rs).filter fun x => !(x.sliv.start ≤ m)
    now.map (fun x => (x.index, j)) ++ assign n (j + 1) rest

/-- Occasions are numbered from the first one onwards. -/
theorem assign_ge (fuel j : Nat) (rs : List Row) : ∀ p ∈ assign fuel j rs, j ≤ p.2 := by
  induction fuel generalizing j rs with
  | zero => intro p hp; simp [assign] at hp
  | succ n ih =>
    cases rs with
    | nil => intro p hp; simp [assign] at hp
    | cons r rs =>
      intro p hp
      simp only [assign, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨x, _, rfl⟩ | hp
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih _ _ p hp)

/-- Rows of an occasion all contain a common symbol, so they overlap each other: the UE is not
expected to receive more than one of them in a slot. A row with an occasion assigned from
`j` onwards in the first round starts by `m` and ends at `m` or later. -/
@[req "REQ-38213-9.1.2.1-201"]
theorem first_round_common_symbol (r : Row) (rs : List Row) (x : Row) (hx : x ∈ r :: rs)
    (h : x.sliv.start ≤ smallestLast r rs) :
    x.sliv.start ≤ smallestLast r rs ∧ smallestLast r rs ≤ x.last :=
  ⟨h, smallestLast_le r rs x hx⟩

/-- Rows that remain after a round start after `m`, hence do not overlap the row that ends
at `m`. -/
theorem remaining_after_m (r : Row) (rs : List Row) (x : Row)
    (hx : x ∈ (r :: rs).filter fun y => !(y.sliv.start ≤ smallestLast r rs)) :
    smallestLast r rs < x.sliv.start := by
  have := (List.mem_filter.1 hx).2
  simpa using this

/-! ### Removing rows before the assignment -/

/-- Without multi-PDSCH tables `R` is the table of the DCI formats, with them it is the rows
of the SLIV entries (`R_T`, with `R'_T` for bundling). -/
@[req "REQ-38213-9.1.2.1-092" "REQ-38213-9.1.2.1-093" "REQ-38213-9.1.2.1-095"
  "REQ-38213-9.1.2.1-098"]
def rowSet (multiTable : Bool) (table rT : List Row) : List Row :=
  if multiTable then rT else table

/-- A slot is skipped when the UL slot of the PUCCH is at or after the slot of an active BWP
change and the DL slot is before it. -/
@[req "REQ-38213-9.1.2.1-102" "REQ-38213-9.1.2.1-103"]
def skippedForBwpChange (ulSlot changeUlSlot dlSlot changeDlSlot : Nat) : Bool :=
  changeUlSlot ≤ ulSlot && dlSlot < changeDlSlot

/-- Rows that overlap an UL symbol in each slot of the repetition are removed, unless
`timeDomainHARQ-BundlingType1` is used. -/
@[req "REQ-38213-9.1.2.1-106" "REQ-38213-9.1.2.1-107" "REQ-38213-9.1.2.1-109"
  "REQ-38213-9.1.2.1-112"]
def pruneUl (bundling : Bool) (ulEverySlot : Row → Bool) (rows : List Row) : List Row :=
  if bundling then rows else rows.filter fun r => !ulEverySlot r

theorem pruneUl_subset (b : Bool) (p : Row → Bool) (rows : List Row) :
    ∀ r ∈ pruneUl b p rows, r ∈ rows := by
  intro r hr
  unfold pruneUl at hr
  split at hr
  · exact hr
  · exact (List.mem_filter.1 hr).1

/-- One DL slot: a single occasion without multi-PDSCH capability, else the grouping. -/
@[req "REQ-38213-9.1.2.1-116" "REQ-38213-9.1.2.1-119" "REQ-38213-9.1.2.1-122"
  "REQ-38213-9.1.2.1-135"]
def slotAssign (multiPdsch : Bool) (j : Nat) (rows : List Row) : List (Nat × Nat) :=
  if multiPdsch then assign rows.length j rows else rows.map fun r => (r.index, j)

/-! ### The loops over DL slots and `K_1` -/

/-- The next free occasion number after the assignments `l` made from `j`. -/
def nextFree (j : Nat) (l : List (Nat × Nat)) : Nat := l.foldl (fun a p => max a (p.2 + 1)) j

theorem nextFree_ge (j : Nat) (l : List (Nat × Nat)) : j ≤ nextFree j l := by
  unfold nextFree
  induction l generalizing j with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Over the DL slots of all slot timing values, occasions numbered consecutively from
`j = 0`: `slots` are the usable rows of each DL slot, in the order of `k` and `n_D`. -/
@[req "REQ-38213-9.1.2.1-081" "REQ-38213-9.1.2.1-082" "REQ-38213-9.1.2.1-083"
  "REQ-38213-9.1.2.1-141"]
def allOccasions (multiPdsch : Bool) : Nat → List (List Row) → List (List (Nat × Nat))
  | _, [] => []
  | j, rows :: rest =>
    let a := slotAssign multiPdsch j rows
    a :: allOccasions multiPdsch (nextFree j a) rest

theorem allOccasions_length (m : Bool) (j : Nat) (slots : List (List Row)) :
    (allOccasions m j slots).length = slots.length := by
  induction slots generalizing j with
  | nil => rfl
  | cons a t ih => simp [allOccasions, ih]

/-- With `K_1` indices `k = 0 … C(K_1) - 1` and `N_k` DL slots for each, the DL slot `n_D` of
index `k` is visited in increasing order of `k` then `n_D`. -/
@[req "REQ-38213-9.1.2.1-084" "REQ-38213-9.1.2.1-089" "REQ-38213-9.1.2.1-091"
  "REQ-38213-9.1.2.1-137"]
def visitOrder (nSlots : List Nat) : List (Nat × Nat) :=
  nSlots.zipIdx.flatMap fun p => (List.range p.1).map fun nD => (p.2, nD)

theorem visitOrder_length (l : List Nat) : (visitOrder l).length = l.sum := by
  unfold visitOrder
  rw [List.length_flatMap]
  have : ∀ (l : List Nat) (n : Nat),
      ((l.zipIdx n).map fun p => ((List.range p.1).map fun nD => (p.2, nD)).length).sum
        = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => intro n; simp [List.zipIdx_cons]
  exact this l 0

/-- With `timeDomainHARQ-BundlingType1` only the last SLIV of a row counts as received. -/
@[req "REQ-38213-9.1.2.1-285"]
def bundlingReceived (bundling lastSliv : Bool) : Bool := !bundling || lastSliv

/-- A DL BWP switch is not expected within `N_3` symbols before the PUCCH with HARQ-ACK. -/
@[req "REQ-38213-9.1.2.1-212"]
def bwpSwitchAllowed (dciEnd pucchStart n3 : Nat) : Bool := dciEnd + n3 ≤ pucchStart

end FiveGLean.TS38213.Type1Occ
