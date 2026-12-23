/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchTdd

/-!
# TS 36.213 clause 10.1.3.2.1: TDD channel selection with two serving cells

The association-set size `M`, the DAI mapping to `HARQ-ACK(j)`, Tables 10.1.3.2-1 to -4 for
`M ≤ 2` and the time-domain bundling tables 10.1.3.2-5 and -6 for `M = 3` and `M = 4`.

Tables 10.1.3.2-1 to -3 are, row for row, Tables 10.1.3-5 to -7 of one cell. In the `M = 3` and
`M = 4` tables, the transmission is a function of one count per cell, and the Reed-Muller input
bits are the two counts written in binary.
-/

namespace FiveGLean.TS36213.Pucch

/-! ### Subframes and bits of the two cells -/

/-- With different UL/DL configurations, `M` is the larger of the two set sizes. -/
@[req "REQ-36213-10.1.3.2.1-001"]
def bigMTwoCells (mPrimary mSecondary : Nat) : Nat := max mPrimary mSecondary

/-- The responses of a cell with fewer subframes are completed with DTX. -/
@[req "REQ-36213-10.1.3.2.1-002" "REQ-36213-10.1.3.2.1-003"]
def padDtx (bigM : Nat) (responses : List Resp) : List Resp :=
  responses ++ List.replicate (bigM - responses.length) .dtx

/-- Padding reaches `M` positions and adds no acknowledgement. -/
theorem padDtx_spec (bigM : Nat) (r : List Resp) (h : r.length ≤ bigM) :
    (padDtx bigM r).length = bigM ∧ ∀ x ∈ padDtx bigM r, x = .ack → x ∈ r := by
  constructor
  · simp only [padDtx, List.length_append, List.length_replicate]
    omega
  · intro x hx hack
    simp only [padDtx, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, hx⟩
    · exact hx
    · rw [hx] at hack
      exact absurd hack (by decide)

/-- With `M = 1`, the HARQ-ACK bits: two for a cell with a transmission mode of two transport
blocks, one otherwise. -/
@[req "REQ-36213-10.1.3.2.1-004" "REQ-36213-10.1.3.2.1-005"]
def selectionBits (twoBlockModes : List Bool) : Nat :=
  (twoBlockModes.map fun two => if two then 2 else 1).sum

/-- Two cells give between 2 and 4 bits, the range of Tables 10.1.3.2-1 to -3. -/
theorem selectionBits_two : ∀ a b : Bool, 2 ≤ selectionBits [a, b] ∧ selectionBits [a, b] ≤ 4 := by
  decide

/-- Tables 10.1.3.2-1, -2 and -3 (`A = 2, 3, 4`), which are Tables 10.1.3-5 to -7. -/
@[req "REQ-36213-10.1.3.2.1-006"]
def tableCells : Nat → List Row
  | 2 => tableB2
  | 3 => tableB3
  | _ => tableB4

/-- Table 10.1.3.2-4, `M = 2`: the cell and the subframe of `HARQ-ACK(j)`. -/
@[req "REQ-36213-10.1.3.2.1-007"]
def cellSubframe (j : Fin 4) : Nat × Nat := (j.val / 2, j.val % 2)

/-- The four positions are the two subframes of each of the two cells. -/
theorem cellSubframe_covers :
    (List.finRange 4).map cellSubframe = [(0, 0), (0, 1), (1, 0), (1, 1)] := by
  decide

/-- The PUCCH resource of the secondary cell assignments, from their TPC fields (Table
10.1.2.2.1-2), which carry the same value. -/
@[req "REQ-36213-10.1.3.2.1-008" "REQ-36213-10.1.3.2.1-009" "REQ-36213-10.1.3.2.1-013"
  "REQ-36213-10.1.3.2.1-014"]
def secondaryTpc {α : Type} (configured : Fin 4 → α) (fields : List (Fin 4)) : Option α :=
  tpcResource configured fields

/-! ### DAI mapping -/

/-- `HARQ-ACK(j)`, `j < M`, from the responses of the detected assignments, by DAI value.
With a semi-persistent PDSCH (`sps`) it takes position 0 and DAI `j` position `j`; otherwise
DAI `j + 1` takes position `j`. A position without its assignment is DTX. -/
@[req "REQ-36213-10.1.3.2.1-010" "REQ-36213-10.1.3.2.1-011" "REQ-36213-10.1.3.2.1-015"]
def harqByDai (sps : Option Resp) (detected : Nat → Option Resp) (bigM : Nat) : List Resp :=
  (List.range bigM).map fun j =>
    match sps with
    | none => (detected (j + 1)).getD .dtx
    | some r => if j = 0 then r else (detected j).getD .dtx

/-- A missed assignment leaves DTX in its position. -/
theorem harqByDai_missed (detected : Nat → Option Resp) (bigM j : Nat) (h : j < bigM)
    (hm : detected (j + 1) = none) : (harqByDai none detected bigM)[j]? = some .dtx := by
  simp [harqByDai, h, hm]

/-- With TDD configuration 0, the only position is the response of the received assignment. -/
@[req "REQ-36213-10.1.3.2.1-012"]
def harqConfig0 (received : Option Resp) : Resp := received.getD .dtx

/-! ### Tables 10.1.3.2-5 and -6 -/

/-- The count of the `M = 3` table: all three, the first two, the first one, or none. -/
def count3 : List Resp → Fin 4
  | [.ack, .ack, .ack] => 3
  | [.ack, .ack, _] => 2
  | .ack :: _ => 1
  | _ => 0

/-- The count of the `M = 4` table: `(A, A, A, A)` and `(A, DTX, DTX, DTX)` count 1, and an ACK
followed by NACK/DTX counts 0. -/
def count4 : List Resp → Fin 4
  | [.ack, .ack, .ack, .ack] => 1
  | [.ack, .ack, .ack, _] => 3
  | [.ack, .ack, _, _] => 2
  | [.ack, .dtx, .dtx, .dtx] => 1
  | _ => 0

/-- The rows of Tables 10.1.3.2-5 and -6 by the two counts: the resource, `b(0) b(1)` and the
Reed-Muller input bits `o(0..3)`. -/
def pairRow : Fin 4 → Fin 4 → (Nat × Bool × Bool) × List Bool
  | 3, 3 => ((1, true, true), [true, true, true, true])
  | 2, 3 => ((1, false, false), [true, false, true, true])
  | 1, 3 => ((3, true, true), [false, true, true, true])
  | 0, 3 => ((3, false, true), [false, false, true, true])
  | 3, 2 => ((0, true, false), [true, true, true, false])
  | 2, 2 => ((3, true, false), [true, false, true, false])
  | 1, 2 => ((0, false, true), [false, true, true, false])
  | 0, 2 => ((3, false, false), [false, false, true, false])
  | 3, 1 => ((2, true, true), [true, true, false, true])
  | 2, 1 => ((2, false, true), [true, false, false, true])
  | 1, 1 => ((2, true, false), [false, true, false, true])
  | 0, 1 => ((2, false, false), [false, false, false, true])
  | 3, 0 => ((1, true, false), [true, true, false, false])
  | 2, 0 => ((1, false, true), [true, false, false, false])
  | 1, 0 => ((0, true, true), [false, true, false, false])
  | 0, 0 => ((0, false, false), [false, false, false, false])

/-- The transmission for the two counts: nothing when the first primary subframe is DTX and
both counts are 0. -/
@[req "REQ-36213-10.1.3.2.1-016"]
def selectPair (kp ks : Fin 4) (primaryDtx : Bool) : Option (Nat × Bool × Bool) :=
  if kp = 0 ∧ ks = 0 ∧ primaryDtx then none else some (pairRow kp ks).1

/-- The transmission tells both counts. -/
theorem selectPair_decodes : ∀ (kp ks kp' ks' : Fin 4) (d d' : Bool),
    selectPair kp ks d = selectPair kp' ks' d' → (selectPair kp ks d).isSome = true →
      kp = kp' ∧ ks = ks' := by
  decide +kernel

/-- A count written on two bits. -/
def countBits (k : Fin 4) : List Bool := [decide (2 ≤ k.val), decide (k.val % 2 = 1)]

/-- The Reed-Muller input bits are the primary count and the secondary count in binary. -/
theorem pairRow_rm : ∀ kp ks : Fin 4, (pairRow kp ks).2 = countBits kp ++ countBits ks := by
  decide

/-- The resource used always belongs to an assignment the UE detected: resources 0 and 1 to
the first and second primary assignments, 2 and 3 to those of the secondary cell. -/
theorem selectPair_resource_detected : ∀ (kp ks : Fin 4) (d : Bool),
    ∀ s ∈ selectPair kp ks d,
      (s.1 = 0 → 1 ≤ kp.val ∨ d = false) ∧ (s.1 = 1 → 2 ≤ kp.val) ∧
        (s.1 = 2 → 1 ≤ ks.val) ∧ (s.1 = 3 → 2 ≤ ks.val) := by
  decide +kernel

/-- With `M = 3`, a count reports only acknowledged subframes, the first ones. -/
theorem count3_acked : ∀ v ∈ vectors 3, (v.take (count3 v).val).all (· == .ack) = true := by
  decide

/-- So does a count with `M = 4`. -/
theorem count4_acked : ∀ v ∈ vectors 4, (v.take (count4 v).val).all (· == .ack) = true := by
  decide +kernel

/-- With `M = 4` one and four acknowledged subframes are reported alike. -/
theorem count4_overlap :
    count4 [.ack, .ack, .ack, .ack] = count4 [.ack, .dtx, .dtx, .dtx] := by
  decide

end FiveGLean.TS36213.Pucch
