/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck
import FiveGLean.TS38213.Type2SubCodebooks

/-!
# TS 38.213 clause 9.1.3.1: second sub-codebook for DCI format 1_3

A DCI format 1_3 schedules PDSCHs on several serving cells of a set. Each counted DCI format
takes a block of `width` bits: the bits of the scheduled cells in increasing cell index,
padded with NACK. The block is placed by the same `j`, `V_temp` pseudo-code as the unicast
codebook (`HarqAck.t2Step`). HARQ-ACK values are `true` for ACK.
-/

namespace FiveGLean.TS38213.Type2Mc

open FiveGLean.TS38213.Type2Sub FiveGLean.TS38213.HarqAck

/-- A scheduled cell of a DCI format 1_3: whether the active DL BWP changed, whether the
cell is configured for two codewords, and the bits of the received transport blocks. -/
structure McCell where
  bwpChanged : Bool
  twoCw : Bool
  tbs : List Bool

/-- Bits of one scheduled cell. With spatial bundling one bit, the AND of the transport
blocks; without it one or two bits. A BWP change not triggered in the occasion gives NACK. -/
@[req "REQ-38213-9.1.3.1-238" "REQ-38213-9.1.3.1-249" "REQ-38213-9.1.3.1-250" "REQ-38213-9.1.3.1-253"]
def cellBits (bundling : Bool) (c : McCell) : List Bool :=
  if bundling then
    [!c.bwpChanged && !c.tbs.isEmpty && c.tbs.all id]
  else
    let n := if c.twoCw then 2 else 1
    if c.bwpChanged then List.replicate n false
    else (c.tbs ++ List.replicate n false).take n

/-- The number of bits of a cell is one with bundling, else the configured codewords. -/
theorem cellBits_length (b : Bool) (c : McCell) :
    (cellBits b c).length = if b then 1 else if c.twoCw then 2 else 1 := by
  unfold cellBits
  cases b <;> cases h : c.twoCw <;> cases hb : c.bwpChanged <;> simp [List.length_take] <;> omega

/-- A BWP change makes every bit of the cell NACK. -/
@[req "REQ-38213-9.1.3.1-239" "REQ-38213-9.1.3.1-240" "REQ-38213-9.1.3.1-241" "REQ-38213-9.1.3.1-288"]
theorem cellBits_bwpChanged (b : Bool) (c : McCell) (h : c.bwpChanged = true) :
    ∀ x ∈ cellBits b c, x = false := by
  intro x hx
  unfold cellBits at hx
  cases b <;> simp_all [List.mem_replicate]

/-- The block of one DCI format 1_3: the cells in order, then NACK up to the width. -/
@[req "REQ-38213-9.1.3.1-260" "REQ-38213-9.1.3.1-261" "REQ-38213-9.1.3.1-305" "REQ-38213-9.1.3.1-306"]
def block (width : Nat) (bundling : Bool) (cells : List McCell) : List Bool :=
  pad width (cells.flatMap (cellBits bundling))

/-- When the cells fit, the block has exactly `width` bits. -/
theorem block_length (w : Nat) (b : Bool) (cells : List McCell)
    (h : (cells.flatMap (cellBits b)).length ≤ w) : (block w b cells).length = w := by
  unfold block
  rw [pad_length]
  exact Nat.max_eq_left h

/-- The width: with bundling the maximum number of cells of a set, without it the maximum
number of transport blocks. `sets` gives the codewords of each cell that a DCI can schedule. -/
@[req "REQ-38213-9.1.3.1-200" "REQ-38213-9.1.3.1-201"]
def width (bundling : Bool) (sets : List (List Nat)) : Nat :=
  (sets.map fun s => if bundling then s.length else s.sum).max?.getD 0

/-- With bundling every block fits its cells: a set of at most `width` cells. -/
theorem block_length_bundled (sets : List (List Nat)) (s : List Nat) (hs : s ∈ sets)
    (cells : List McCell) (h : cells.length ≤ s.length) :
    (block (width true sets) true cells).length = width true sets := by
  apply block_length
  have h1 : ∀ l : List McCell, (l.flatMap (cellBits true)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, cellBits_length, ih, Nat.add_comm]
  rw [h1]
  refine Nat.le_trans h ?_
  unfold width
  have hm : s.length ∈ sets.map (fun s => if true then s.length else s.sum) :=
    List.mem_map.2 ⟨s, hs, rfl⟩
  cases hmax : (sets.map (fun s => if true then s.length else s.sum)).max? with
  | none =>
    rw [List.max?_eq_none_iff] at hmax
    rw [hmax] at hm
    exact absurd hm (List.not_mem_nil)
  | some a => exact (List.max?_eq_some_iff.1 hmax).2 _ hm

/-- The detection of one DCI format 1_3: its block takes the place of the `N_TB` bits. -/
@[req "REQ-38213-9.1.3.1-264" "REQ-38213-9.1.3.1-309"]
def detection (cField : Fin 4) (tField : Option (Fin 4)) (w : Nat) (bundling : Bool)
    (cells : List McCell) : Detection :=
  ⟨cField, tField, block w bundling cells⟩

/-- The second sub-codebook: DCI formats in pseudo-code order, `j` and `V_temp` as in the
unicast codebook, with `width` bits per counted DCI format. -/
@[req "REQ-38213-9.1.3.1-189" "REQ-38213-9.1.3.1-199" "REQ-38213-9.1.3.1-212" "REQ-38213-9.1.3.1-217"]
def run (w : Nat) (tD : Nat) (ds : List Detection) : T2State :=
  ds.foldl (fun s d => t2Step w s d tD) {}

/-- A DCI format 1_3 belongs to the second sub-codebook when it schedules more than one cell,
or indicates SCell dormancy together with a PDSCH. -/
@[req "REQ-38213-9.1.3.1-190" "REQ-38213-9.1.3.1-191" "REQ-38213-9.1.3.1-193"]
def inSecond (scheduledCells : Nat) (dormancyIndicated : Bool) : Bool :=
  decide (1 < scheduledCells) || (dormancyIndicated && decide (1 ≤ scheduledCells))

/-- The sub-codebook sent is the first followed by the second. -/
theorem appended_length (a b : List Bool) : (appendSub a b).length = a.length + b.length := by
  simp [appendSub]

end FiveGLean.TS38213.Type2Mc
