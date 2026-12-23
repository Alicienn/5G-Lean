/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchTdd

/-!
# TS 36.213 clauses 10.1.3A and 10.2: uplink HARQ-ACK timing

The DL-reference UL/DL configuration of Table 10.2-1, the FDD-cell association sets of Table
10.1.3A-1, the association sets of carrier aggregation, the FDD and repetition timing rules and
the BL/CE transmission starts.

Table 10.2-1 is checked: without cross-carrier scheduling the reference configuration has
exactly the uplink subframes common to both cells, and with it the reference is the primary
configuration. With either, every downlink subframe that can be acknowledged is acknowledged
exactly once.
-/

namespace FiveGLean.TS36213.Ul

open FiveGLean.TS36213.HarqAck (isUplink)
open FiveGLean.TS36213.Pucch (assocSet targets dlSubframes)

/-! ### Table 10.2-1 -/

/-- The rows of one set of Table 10.2-1: the (primary, secondary) pairs and the reference. -/
def setRows : Nat → List (List (Fin 7 × Fin 7) × Fin 7)
  | 1 => [([(0, 0)], 0), ([(1, 0), (1, 1), (1, 6)], 1), ([(2, 0), (2, 2), (2, 1), (2, 6)], 2),
      ([(3, 0), (3, 3), (3, 6)], 3), ([(4, 0), (4, 1), (4, 3), (4, 4), (4, 6)], 4),
      ([(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6)], 5), ([(6, 0), (6, 6)], 6)]
  | 2 => [([(0, 1), (6, 1)], 1), ([(0, 2), (1, 2), (6, 2)], 2), ([(0, 3), (6, 3)], 3),
      ([(0, 4), (1, 4), (3, 4), (6, 4)], 4),
      ([(0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (6, 5)], 5), ([(0, 6)], 6)]
  | 3 => [([(3, 1), (1, 3)], 4), ([(3, 2), (4, 2), (2, 3), (2, 4)], 5)]
  | 4 => [([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], 0),
      ([(1, 2), (1, 4), (1, 5)], 1), ([(2, 5)], 2), ([(3, 4), (3, 5)], 3), ([(4, 5)], 4),
      ([(6, 1), (6, 2), (6, 3), (6, 4), (6, 5)], 6)]
  | 5 => [([(1, 3)], 1), ([(2, 3), (2, 4)], 2), ([(3, 1), (3, 2)], 3), ([(4, 2)], 4)]
  | _ => []

/-- All pairs of a set. -/
def setPairs (i : Nat) : List (Fin 7 × Fin 7) := (setRows i).flatMap (·.1)

/-- All 49 pairs of configurations. -/
def allPairs : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun p => (List.finRange 7).map fun s => (p, s)

/-- Sets 1 to 3 list every pair exactly once, and Sets 4 and 5 (cross-carrier scheduling)
list exactly the pairs of Sets 2 and 3. -/
theorem sets_partition :
    (setPairs 1 ++ setPairs 2 ++ setPairs 3).Perm allPairs ∧
      (setPairs 4 ++ setPairs 5).Perm (setPairs 2 ++ setPairs 3) := by
  decide +kernel

/-- The DL-reference UL/DL configuration of the secondary cell: from Set 1, else from Sets 2
and 3 without cross-carrier scheduling and Sets 4 and 5 with it. -/
def dlReference (cross : Bool) (p s : Fin 7) : Option (Fin 7) :=
  let rows := setRows 1 ++
    (if cross then setRows 4 ++ setRows 5 else setRows 2 ++ setRows 3)
  (rows.find? fun r => r.1.contains (p, s)).map (·.2)

/-- Every pair has a reference. -/
theorem dlReference_total : ∀ (c : Bool) (p s : Fin 7), (dlReference c p s).isSome = true := by
  decide +kernel

/-- Without cross-carrier scheduling, the uplink subframes of the reference configuration are
exactly those common to the primary and secondary configurations. -/
theorem dlReference_common_uplink :
    ∀ p s : Fin 7, ∀ r ∈ dlReference false p s, ∀ n < 10,
      isUplink r n = (isUplink p n && isUplink s n) := by
  decide +kernel

/-- With cross-carrier scheduling, the reference is the primary configuration. -/
theorem dlReference_cross : ∀ p s : Fin 7, ∀ r ∈ dlReference true p s, r = p := by
  decide +kernel

/-! ### Association sets with several cells -/

/-- The set `K_c`: the elements of the reference set whose subframe `n - k` is downlink or
special on the cell. -/
@[req "REQ-36213-10.2-007" "REQ-36213-10.2-008" "REQ-36213-10.2-009"]
def cellAssocSet (ref cell : Fin 7) (n : Nat) : List Nat :=
  (assocSet ref n).filter fun k => !isUplink cell (n + 20 - k)

/-- Without cross-carrier scheduling, every downlink subframe of the secondary cell is
acknowledged exactly once. -/
theorem cellAssocSet_covers :
    ∀ p s : Fin 7, ∀ r ∈ dlReference false p s,
      (targets (cellAssocSet r s)).Perm (dlSubframes s) := by
  decide +kernel

/-- With cross-carrier scheduling, exactly the subframes downlink on both cells, those where
the primary cell can schedule, are acknowledged once. -/
theorem cellAssocSet_covers_cross :
    ∀ p s : Fin 7, (targets (cellAssocSet p s)).Perm
      ((dlSubframes s).filter fun n => !isUplink p n) := by
  decide +kernel

/-- One serving cell, or cells of one configuration: the set of Table 10.1.3.1-1. -/
@[req "REQ-36213-10.2-006"]
def sameConfigAssocSet (c : Fin 7) (n : Nat) : List Nat := assocSet c n

/-- It is `K_c` of the configuration with itself. -/
theorem sameConfigAssocSet_eq :
    ∀ c : Fin 7, ∀ n < 10, sameConfigAssocSet c n = cellAssocSet c c n := by
  decide +kernel

/-- Table 10.1.3A-1: the set of an FDD serving cell with a TDD primary cell, per DL-reference
configuration. -/
def fddCellRow : Fin 7 → List (Nat × List Nat)
  | 0 => [(2, [6, 5]), (3, [5, 4]), (4, [4]), (7, [6, 5]), (8, [5, 4]), (9, [4])]
  | 1 => [(2, [7, 6]), (3, [6, 5, 4]), (7, [7, 6]), (8, [6, 5, 4])]
  | 2 => [(2, [8, 7, 6, 5, 4]), (7, [8, 7, 6, 5, 4])]
  | 3 => [(2, [11, 10, 9, 8, 7, 6]), (3, [6, 5]), (4, [5, 4])]
  | 4 => [(2, [12, 11, 10, 9, 8, 7]), (3, [7, 6, 5, 4])]
  | 5 => [(2, [13, 12, 11, 10, 9, 8, 7, 6, 5, 4])]
  | 6 => [(2, [8, 7]), (3, [7, 6]), (4, [6, 5]), (7, [7]), (8, [7, 6, 5])]

/-- The set of an FDD serving cell: Table 10.1.3A-1 without cross-carrier scheduling, else
Table 10.1.3.1-1. -/
@[req "REQ-36213-10.2-010" "REQ-36213-10.2-011"]
def fddCellAssocSet (cross : Bool) (ref : Fin 7) (n : Nat) : List Nat :=
  if cross then assocSet ref n else ((fddCellRow ref).lookup n).getD []

/-- With Table 10.1.3A-1, every subframe of the FDD cell is acknowledged exactly once, in an
uplink subframe at least 4 later. -/
theorem fddCell_covers : ∀ r : Fin 7,
    (targets (fddCellAssocSet false r)).Perm (List.range 10) ∧
      ∀ n < 10, ∀ k ∈ fddCellAssocSet false r n, 4 ≤ k ∧ isUplink r n = true := by
  decide +kernel

/-! ### FDD timing and repetition -/

/-- With FDD, the HARQ-ACK of the PDSCH of subframe `n - 4` is sent in subframe `n`. -/
@[req "REQ-36213-10.2-001" "REQ-36213-10.2-022" "REQ-36213-10.2-023"]
def ackSubframeFdd (pdsch : Nat) : Nat := pdsch + 4

/-- The starts of repeated HARQ-ACKs, from the subframes where a HARQ-ACK would start, in
order: one is sent only when no repetition is running. `busy` is the first free subframe. -/
@[req "REQ-36213-10.2-002" "REQ-36213-10.2-003" "REQ-36213-10.2-004" "REQ-36213-10.2-005"]
def repetitionStarts (nRep busy : Nat) : List Nat → List Nat
  | [] => []
  | d :: rest =>
    if busy ≤ d then d :: repetitionStarts nRep (d + nRep) rest
    else repetitionStarts nRep busy rest

/-- The sent HARQ-ACKs do not overlap: each starts after the repetitions of the previous
ones. -/
theorem repetitionStarts_disjoint (nRep busy : Nat) (l : List Nat) :
    (repetitionStarts nRep busy l).Pairwise (fun a b => a + nRep ≤ b) ∧
      ∀ x ∈ repetitionStarts nRep busy l, busy ≤ x := by
  induction l generalizing busy with
  | nil => simp [repetitionStarts]
  | cons d rest ih =>
    unfold repetitionStarts
    split
    · rename_i h
      obtain ⟨hp, hb⟩ := ih (d + nRep)
      refine ⟨List.pairwise_cons.2 ⟨hb, hp⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · have := hb x hx
        omega
    · exact ih busy

/-- With TDD repetition, the same rule over the uplink subframes, counted by their order. -/
@[req "REQ-36213-10.2-012" "REQ-36213-10.2-013" "REQ-36213-10.2-014" "REQ-36213-10.2-015"]
def repetitionStartsTdd (c : Fin 7) (nRep : Nat) (wanted : List Nat) : List Nat :=
  repetitionStarts nRep 0 (wanted.map fun n => ((List.range n).filter (isUplink c)).length)

/-- TDD repetitions do not overlap, counted in uplink subframes. -/
theorem repetitionStartsTdd_disjoint (c : Fin 7) (nRep : Nat) (wanted : List Nat) :
    (repetitionStartsTdd c nRep wanted).Pairwise (fun a b => a + nRep ≤ b) :=
  (repetitionStarts_disjoint nRep 0 _).1

/-- With TDD bundling, a UE that missed an assignment does not send HARQ-ACK alone. -/
@[req "REQ-36213-10.2-016"]
def sendsBundledAck (missed onlyUci : Bool) : Bool := !(missed && onlyUci)

/-! ### BL/CE UEs -/

/-- The start subframes of the HARQ-ACK of consecutive TB bundles: bundle `b` at least 4
subframes after its last PDSCH `n_b`, and after the repetitions of bundle `b - 1`. Each element
of `bundles` is `(n_b, N_b)`; `free` is the first subframe after the previous bundle. -/
@[req "REQ-36213-10.2-018" "REQ-36213-10.2-019" "REQ-36213-10.2-021"]
def bundleStarts (free : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (n, rep) :: rest =>
    let s := max (n + 4) free
    (s, rep) :: bundleStarts (s + rep) rest

/-- Every bundle starts at least 4 subframes after its PDSCH, and the bundles' repetitions do
not overlap. -/
theorem bundleStarts_spec (free : Nat) (l : List (Nat × Nat)) :
    (bundleStarts free l).Pairwise (fun a b => a.1 + a.2 ≤ b.1) ∧
      (∀ x ∈ bundleStarts free l, free ≤ x.1) ∧
      List.Forall₂ (fun x y => x.1 + 4 ≤ y.1) l (bundleStarts free l) := by
  induction l generalizing free with
  | nil => simp [bundleStarts]
  | cons a rest ih =>
    obtain ⟨n, rep⟩ := a
    obtain ⟨hp, hb, hf⟩ := ih (max (n + 4) free + rep)
    simp only [bundleStarts]
    refine ⟨List.pairwise_cons.2 ⟨fun x hx => hb x hx, hp⟩, ?_,
      List.Forall₂.cons (Nat.le_max_left _ _) hf⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_max_right _ _
    · have := hb x hx
      omega

/-- With half-duplex FDD the first bundle also waits two subframes after the last PDSCH. -/
def halfDuplexFree (lastPdsch : Nat) : Nat := lastPdsch + 2

/-- A single HARQ-ACK of a BL/CE UE: `k` subframes (4, or the delay of the DCI) after the last
PDSCH subframe, plus `K_offset`, then in consecutive BL/CE uplink subframes. -/
@[req "REQ-36213-10.2-017" "REQ-36213-10.2-020"]
def blceStart (lastPdsch k kOffset : Nat) : Nat := lastPdsch + k + kOffset

/-- Two partly colliding HARQ-ACKs `(last PDSCH, subframes)`: the one of the later PDSCH set
is dropped. -/
@[req "REQ-36213-10.2-024"]
def resolveCollision (a b : Nat × List Nat) : List (Nat × List Nat) :=
  if a.2.any (b.2.contains ·) then (if a.1 ≤ b.1 then [a] else [b]) else [a, b]

/-- What is left does not collide when the two inputs collided. -/
theorem resolveCollision_one (a b : Nat × List Nat) (h : a.2.any (b.2.contains ·) = true) :
    (resolveCollision a b).length = 1 := by
  unfold resolveCollision
  rw [ite_eq_left h]
  split <;> rfl

end FiveGLean.TS36213.Ul
